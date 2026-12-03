from __future__ import annotations

import math
from typing import TYPE_CHECKING

import cupy as cp
import numpy as np

from fastmlfe2_eval.estimator._types import (
    compute_initial_means,
    compute_level_schedule,
    validate_f32_params,
)

if TYPE_CHECKING:
    from numpy.typing import NDArray

    from fastmlfe2_eval.estimator._types import EstimatorParams

_CUDA_SOURCE = r"""
__device__ __forceinline__ float clamp01_safe(float x) {
    return (x > 0.0f) ? ((x < 1.0f) ? x : 1.0f) : 0.0f;
}

__device__ __forceinline__ float signed_ratio(float wa, float wb) {
    float s = wa + wb;
    if (s == 0.0f) return 0.5f;
    return (wb <= wa) ? (wb / s) : -(wa / s);
}

__device__ __forceinline__ float signed_lerp(float a, float b, float st) {
    bool neg = signbit(st);
    float base = neg ? b : a;
    float other = neg ? a : b;
    return fmaf(fabsf(st), other - base, base);
}

__device__ __forceinline__ int resize_coord(int i_dst, int src_size, int dst_size) {
    long long c = ((long long)i_dst * (long long)src_size) / (long long)dst_size;
    long long cap = (long long)(src_size - 1);
    return (int)(c < cap ? c : cap);
}

__device__ __forceinline__ void solve_pixel_ideal(
    float a_raw,
    float a_l, float a_r, float a_u, float a_d,
    const float *I_px,
    const float *Fl, const float *Fr, const float *Fu, const float *Fd,
    const float *Bl, const float *Br, const float *Bu, const float *Bd,
    float eps_s, float omega_s, float inv_scale_up,
    float *F_out, float *B_out
) {
    const float min_normal = 0x1.0p-126f;
    const float inv_min_normal = 0x1.0p+126f;
    const float huge_thresh = 0x1.fffffep+123f;  // FLT_MAX / 16 exact

    float a0 = clamp01_safe(a_raw);
    float a1 = 1.0f - a0;
    float t0 = omega_s * fabsf(a0 - clamp01_safe(a_l));
    float t1 = omega_s * fabsf(a0 - clamp01_safe(a_r));
    float t2 = omega_s * fabsf(a0 - clamp01_safe(a_u));
    float t3 = omega_s * fabsf(a0 - clamp01_safe(a_d));
    float hi = fmaxf(eps_s, fmaxf(fmaxf(t0, t1), fmaxf(t2, t3)));

    float u0, u1, u2, u3, u01, u23, U;
    if (hi == 0.0f) {
        u0 = u1 = u2 = u3 = 1.0f;
        u01 = 2.0f;
        u23 = 2.0f;
        U = 4.0f;
    } else if (hi >= min_normal && hi <= inv_min_normal) {
        float inv_hi = 1.0f / hi;
        float eps_n = eps_s * inv_hi;
        u0 = eps_n + t0 * inv_hi;
        u1 = eps_n + t1 * inv_hi;
        u2 = eps_n + t2 * inv_hi;
        u3 = eps_n + t3 * inv_hi;
        u01 = u0 + u1;
        u23 = u2 + u3;
        U = u01 + u23;
    } else {
        float eps_n = eps_s / hi;
        u0 = eps_n + (t0 / hi);
        u1 = eps_n + (t1 / hi);
        u2 = eps_n + (t2 / hi);
        u3 = eps_n + (t3 / hi);
        u01 = u0 + u1;
        u23 = u2 + u3;
        U = u01 + u23;
    }

    float t01 = signed_ratio(u0, u1);
    float t23 = signed_ratio(u2, u3);
    float t0123 = signed_ratio(u01, u23);

    float q = fmaf(a0, a0, a1 * a1);
    float gF, gB;
    if (inv_scale_up != 1.0f) {
        float W_true = (hi * inv_scale_up) * U;
        float inv_D = 1.0f / (W_true + q);
        gF = a0 * inv_D;
        gB = a1 * inv_D;
    } else if (hi <= huge_thresh) {
        float inv_D = 1.0f / fmaf(hi, U, q);
        gF = a0 * inv_D;
        gB = a1 * inv_D;
    } else {
        float inv_Ds = 1.0f / (U + q / hi);
        gF = (a0 / hi) * inv_Ds;
        gB = (a1 / hi) * inv_Ds;
    }

    #pragma unroll
    for (int c = 0; c < 3; c++) {
        float mu_F = signed_lerp(
            signed_lerp(Fl[c], Fr[c], t01), signed_lerp(Fu[c], Fd[c], t23), t0123);
        float mu_B = signed_lerp(
            signed_lerp(Bl[c], Br[c], t01), signed_lerp(Bu[c], Bd[c], t23), t0123);
        float img = I_px[c];
        float r = fmaf(a0, img - mu_F, a1 * (img - mu_B));
        F_out[c] = clamp01_safe(fmaf(gF, r, mu_F));
        B_out[c] = clamp01_safe(fmaf(gB, r, mu_B));
    }
}

extern "C" __global__
void resize_nearest(
    float *dst, const float *src, int w_src, int h_src, int w_dst, int h_dst, int depth
) {
    int x_dst = blockDim.x * blockIdx.x + threadIdx.x;
    int y_dst = blockDim.y * blockIdx.y + threadIdx.y;
    if (x_dst >= w_dst || y_dst >= h_dst) return;
    int x_src = resize_coord(x_dst, w_src, w_dst);
    int y_src = resize_coord(y_dst, h_src, h_dst);
    float *ptr_dst = dst + ((size_t)y_dst * w_dst + x_dst) * depth;
    const float *ptr_src = src + ((size_t)y_src * w_src + x_src) * depth;
    for (int c = 0; c < depth; c++) {
        ptr_dst[c] = ptr_src[c];
    }
}

extern "C" __global__
void ml_fused_resize_iterate(
    float *F, float *B, const float *F_prev, const float *B_prev,
    const float *image, const float *alpha,
    int w, int h, int w_prev, int h_prev,
    float eps_s, float omega_s, float inv_scale_up
) {
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;

    int xl = x > 0 ? x - 1 : 0;
    int xr = x + 1 < w ? x + 1 : w - 1;
    int yu = y > 0 ? y - 1 : 0;
    int yd = y + 1 < h ? y + 1 : h - 1;

    size_t i = (size_t)y * w + x;
    size_t pl = (size_t)resize_coord(y, h_prev, h) * w_prev + resize_coord(xl, w_prev, w);
    size_t pr = (size_t)resize_coord(y, h_prev, h) * w_prev + resize_coord(xr, w_prev, w);
    size_t pu = (size_t)resize_coord(yu, h_prev, h) * w_prev + resize_coord(x, w_prev, w);
    size_t pd = (size_t)resize_coord(yd, h_prev, h) * w_prev + resize_coord(x, w_prev, w);

    solve_pixel_ideal(
        alpha[i],
        alpha[(size_t)y * w + xl], alpha[(size_t)y * w + xr],
        alpha[(size_t)yu * w + x], alpha[(size_t)yd * w + x],
        image + i * 3,
        F_prev + pl * 3, F_prev + pr * 3, F_prev + pu * 3, F_prev + pd * 3,
        B_prev + pl * 3, B_prev + pr * 3, B_prev + pu * 3, B_prev + pd * 3,
        eps_s, omega_s, inv_scale_up,
        F + i * 3, B + i * 3
    );
}

extern "C" __global__
void ml_rb_half(
    float *F, float *B, const float *image, const float *alpha,
    int w, int h, float eps_s, float omega_s, float inv_scale_up, int parity
) {
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h || (((x + y) & 1) != parity)) return;

    size_t i = (size_t)y * w + x;
    size_t jl = (size_t)y * w + (x > 0 ? x - 1 : 0);
    size_t jr = (size_t)y * w + (x + 1 < w ? x + 1 : w - 1);
    size_t ju = (size_t)(y > 0 ? y - 1 : 0) * w + x;
    size_t jd = (size_t)(y + 1 < h ? y + 1 : h - 1) * w + x;

    solve_pixel_ideal(
        alpha[i],
        alpha[jl], alpha[jr], alpha[ju], alpha[jd],
        image + i * 3,
        F + jl * 3, F + jr * 3, F + ju * 3, F + jd * 3,
        B + jl * 3, B + jr * 3, B + ju * 3, B + jd * 3,
        eps_s, omega_s, inv_scale_up,
        F + i * 3, B + i * 3
    );
}
"""

_CUDA_MODULE = cp.RawModule(code=_CUDA_SOURCE, options=("--fmad=false",))
_BLOCK = (32, 32)
_HUGE_THRESH_F32 = np.float32(float.fromhex("0x1.fffffep+123"))


def _div_round_up(a: int, b: int) -> int:
    return (a + b - 1) // b


def _subnormal_lift_f32(
    eps: np.float32, omega: np.float32
) -> tuple[np.float32, np.float32, np.float32]:
    min_normal = np.float32(np.finfo(np.float32).tiny)
    s_up = np.float32(math.ldexp(1.0, 26))
    hi_param = max(float(eps), float(omega))
    if float(eps) < float(min_normal * np.float32(8.0)) and hi_param <= float(
        _HUGE_THRESH_F32 / s_up
    ):
        return (
            np.float32(eps * s_up),
            np.float32(omega * s_up),
            np.float32(np.float32(1.0) / s_up),
        )
    return eps, omega, np.float32(1.0)


def estimate_fb_ml(
    input_image: NDArray[np.float32],
    input_alpha: NDArray[np.float32],
    params: EstimatorParams,
) -> tuple[NDArray[np.float32], NDArray[np.float32]]:
    if input_image.ndim != 3 or input_image.shape[2] != 3:
        msg = f"image must be h×w×3, got shape {input_image.shape}"
        raise ValueError(msg)
    if input_alpha.ndim != 2:
        msg = f"alpha must be h×w, got shape {input_alpha.shape}"
        raise ValueError(msg)
    if input_image.shape[:2] != input_alpha.shape:
        msg = f"shape mismatch: image {input_image.shape[:2]} vs alpha {input_alpha.shape}"
        raise ValueError(msg)
    h0, w0, _ = input_image.shape
    if h0 == 0 or w0 == 0:
        msg = f"image and alpha must be non-empty, got shape {input_alpha.shape}"
        raise ValueError(msg)

    eps_f32, omega_f32 = validate_f32_params(params)
    with np.errstate(over="ignore"):
        image_f32 = np.ascontiguousarray(input_image, dtype=np.float32)
        alpha_f32 = np.ascontiguousarray(input_alpha, dtype=np.float32)
    if not (np.all(np.isfinite(image_f32)) and np.all(np.isfinite(alpha_f32))):
        msg = "image and alpha must contain only finite values"
        raise ValueError(msg)

    resize_kernel = _CUDA_MODULE.get_function("resize_nearest")
    fused_kernel = _CUDA_MODULE.get_function("ml_fused_resize_iterate")
    rb_kernel = _CUDA_MODULE.get_function("ml_rb_half")

    schedule = compute_level_schedule(w0, h0, params)
    fg_mean, bg_mean = compute_initial_means(image_f32, alpha_f32)
    eps_s, omega_s, inv_scale_up = _subnormal_lift_f32(
        np.float32(eps_f32),
        np.float32(omega_f32),
    )

    n = h0 * w0
    d_image = cp.asarray(image_f32.reshape(-1), dtype=cp.float32)
    d_alpha = cp.asarray(alpha_f32.reshape(-1), dtype=cp.float32)

    d_F = cp.empty(n * 3, dtype=cp.float32)
    d_B = cp.empty(n * 3, dtype=cp.float32)
    d_F_prev = cp.empty(n * 3, dtype=cp.float32)
    d_B_prev = cp.empty(n * 3, dtype=cp.float32)
    d_image_level = cp.empty(n * 3, dtype=cp.float32)
    d_alpha_level = cp.empty(n, dtype=cp.float32)

    d_F_prev[:3] = cp.asarray(fg_mean, dtype=cp.float32)
    d_B_prev[:3] = cp.asarray(bg_mean, dtype=cp.float32)

    def _resize(dst, src, w_src: int, h_src: int, w_dst: int, h_dst: int, ch: int) -> None:
        grid = (_div_round_up(w_dst, _BLOCK[0]), _div_round_up(h_dst, _BLOCK[1]))
        resize_kernel(grid, _BLOCK, (dst, src, w_src, h_src, w_dst, h_dst, ch))

    n_levels = len(schedule)
    w_prev, h_prev = 1, 1
    for i_level, level in enumerate(schedule):
        w, h, n_iter = level.w, level.h, level.n_iter
        final_level = i_level == n_levels - 1
        if n_iter <= 0:
            _resize(d_F, d_F_prev, w_prev, h_prev, w, h, 3)
            _resize(d_B, d_B_prev, w_prev, h_prev, w, h, 3)
        else:
            if final_level:
                d_img_cur = d_image
                d_alp_cur = d_alpha
            else:
                _resize(d_image_level, d_image, w0, h0, w, h, 3)
                _resize(d_alpha_level, d_alpha, w0, h0, w, h, 1)
                d_img_cur = d_image_level
                d_alp_cur = d_alpha_level
            grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
            fused_kernel(
                grid,
                _BLOCK,
                (
                    d_F,
                    d_B,
                    d_F_prev,
                    d_B_prev,
                    d_img_cur,
                    d_alp_cur,
                    w,
                    h,
                    w_prev,
                    h_prev,
                    eps_s,
                    omega_s,
                    inv_scale_up,
                ),
            )
            for _ in range(n_iter - 1):
                rb_kernel(
                    grid,
                    _BLOCK,
                    (d_F, d_B, d_img_cur, d_alp_cur, w, h, eps_s, omega_s, inv_scale_up, 0),
                )
                rb_kernel(
                    grid,
                    _BLOCK,
                    (d_F, d_B, d_img_cur, d_alp_cur, w, h, eps_s, omega_s, inv_scale_up, 1),
                )

        d_F_prev, d_F = d_F, d_F_prev
        d_B_prev, d_B = d_B, d_B_prev
        w_prev, h_prev = w, h

    F_out = cp.asnumpy(d_F_prev[: n * 3].reshape(h0, w0, 3))
    B_out = cp.asnumpy(d_B_prev[: n * 3].reshape(h0, w0, 3))
    return F_out, B_out
