from __future__ import annotations

from typing import TYPE_CHECKING

import numpy as np

if TYPE_CHECKING:
    from numpy.typing import NDArray

    from fastmlfe2_eval.estimator._types import EstimatorParams

import cupy as cp

from fastmlfe2_eval.estimator._types import (
    compute_level_schedule,
)

_resize_nearest_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void resize_nearest(
    float *dst,
    const float *src,
    int w_src, int h_src,
    int w_dst, int h_dst,
    int depth
){
    int x_dst = blockDim.x * blockIdx.x + threadIdx.x;
    int y_dst = blockDim.y * blockIdx.y + threadIdx.y;
    if (x_dst >= w_dst || y_dst >= h_dst) return;

    int x_src = min(x_dst * w_src / w_dst, w_src - 1);
    int y_src = min(y_dst * h_src / h_dst, h_src - 1);

          float *ptr_dst = dst + (x_dst + y_dst * w_dst) * depth;
    const float *ptr_src = src + (x_src + y_src * w_src) * depth;

    for (int c = 0; c < depth; c++){
        ptr_dst[c] = ptr_src[c];
    }
}
""",
    "resize_nearest",
)

_ml_fused_resize_iterate_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_fused_resize_iterate(
    float *F,
    float *B,
    const float *F_prev_level,
    const float *B_prev_level,
    const float *image,
    const float *alpha,
    int w, int h,
    int w_prev, int h_prev,
    float regularization,
    float gradient_weight
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;

    int i = y * w + x;
    float a0 = alpha[i];
    float a1 = 1.0f - a0;

    if (0 < x && x < w - 1 && 0 < y && y < h - 1){
        int nb_x[4] = {x - 1, x + 1, x, x};
        int nb_y[4] = {y, y, y - 1, y + 1};

        float W = 0.0f;
        float sum_wF[3] = {0.0f, 0.0f, 0.0f};
        float sum_wB[3] = {0.0f, 0.0f, 0.0f};

        for (int d = 0; d < 4; d++){
            int j_prev = min(h_prev - 1, max(0, nb_y[d] * h_prev / h)) * w_prev +
                min(w_prev - 1, max(0, nb_x[d] * w_prev / w));
            float a_nb = alpha[nb_y[d] * w + nb_x[d]];
            float wj = regularization + gradient_weight * fabsf(a0 - a_nb);
            W += wj;
            for (int c = 0; c < 3; c++){
                sum_wF[c] += wj * F_prev_level[j_prev * 3 + c];
                sum_wB[c] += wj * B_prev_level[j_prev * 3 + c];
            }
        }

        float inv_W = 1.0f / W;

        if (a0 < 0.01f || a0 > 0.99f){
            float inv_Wp1 = 1.0f / (W + 1.0f);
            for (int c = 0; c < 3; c++){
                float mu_F = sum_wF[c] * inv_W;
                float mu_B = sum_wB[c] * inv_W;
                float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
                if (a0 < 0.01f){
                    F[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_F));
                    B[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
                } else {
                    F[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
                    B[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_B));
                }
            }
            return;
        }

        float D = W + a0 * a0 + a1 * a1;
        float inv_D = 1.0f / D;
        float a0_inv_D = a0 * inv_D;
        float a1_inv_D = a1 * inv_D;

        for (int c = 0; c < 3; c++){
            float mu_F = sum_wF[c] * inv_W;
            float mu_B = sum_wB[c] * inv_W;
            float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
            F[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_F + a0_inv_D * r));
            B[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_B + a1_inv_D * r));
        }
        return;
    }

    /* Nearest-neighbor lookup into previous level */
    #define NN(gx, gy) \
        (min(h_prev - 1, max(0, (gy) * h_prev / h)) * w_prev + \
         min(w_prev - 1, max(0, (gx) * w_prev / w)))

    int nb_x[4] = {max(0, x-1), min(w-1, x+1), x, x};
    int nb_y[4] = {y, y, max(0, y-1), min(h-1, y+1)};

    float W = 0.0f;
    float sum_wF[3] = {0.0f, 0.0f, 0.0f};
    float sum_wB[3] = {0.0f, 0.0f, 0.0f};

    for (int d = 0; d < 4; d++){
        int j_prev = NN(nb_x[d], nb_y[d]);
        float a_nb = alpha[nb_y[d] * w + nb_x[d]];
        float wj = regularization + gradient_weight * fabsf(a0 - a_nb);
        W += wj;
        for (int c = 0; c < 3; c++){
            sum_wF[c] += wj * F_prev_level[j_prev * 3 + c];
            sum_wB[c] += wj * B_prev_level[j_prev * 3 + c];
        }
    }

    float inv_W = 1.0f / W;

    if (a0 < 0.01f || a0 > 0.99f){
        float inv_Wp1 = 1.0f / (W + 1.0f);
        for (int c = 0; c < 3; c++){
            float mu_F = sum_wF[c] * inv_W;
            float mu_B = sum_wB[c] * inv_W;
            float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
            if (a0 < 0.01f){
                F[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_F));
                B[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
            } else {
                F[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
                B[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_B));
            }
        }
        return;
    }

    float D = W + a0 * a0 + a1 * a1;
    float inv_D = 1.0f / D;
    float a0_inv_D = a0 * inv_D;
    float a1_inv_D = a1 * inv_D;

    for (int c = 0; c < 3; c++){
        float mu_F = sum_wF[c] * inv_W;
        float mu_B = sum_wB[c] * inv_W;
        float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
        F[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_F + a0_inv_D * r));
        B[i*3+c] = fmaxf(0.0f, fminf(1.0f, mu_B + a1_inv_D * r));
    }

    #undef NN
}
""",
    "ml_fused_resize_iterate",
)

_ml_rb_half_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_rb_half(
    float *F,
    float *B,
    const float *image,
    const float *alpha,
    int w,
    int h,
    float regularization,
    float gradient_weight,
    int parity
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;
    if (((x + y) & 1) != parity) return;

    int i = y * w + x;
    float a0 = alpha[i];
    float a1 = 1.0f - a0;

    if (0 < x && x < w - 1 && 0 < y && y < h - 1){
        float W = 0.0f;
        float sum_wF[3] = {0.0f, 0.0f, 0.0f};
        float sum_wB[3] = {0.0f, 0.0f, 0.0f};

        int nb[4] = {
            (x - 1) + y * w,
            (x + 1) + y * w,
            x + (y - 1) * w,
            x + (y + 1) * w,
        };

        for (int d = 0; d < 4; d++){
            int j = nb[d];
            float wj = regularization + gradient_weight * fabsf(a0 - alpha[j]);
            W += wj;
            for (int c = 0; c < 3; c++){
                sum_wF[c] += wj * F[j * 3 + c];
                sum_wB[c] += wj * B[j * 3 + c];
            }
        }

        float inv_W = 1.0f / W;

        if (a0 < 0.01f || a0 > 0.99f){
            float inv_Wp1 = 1.0f / (W + 1.0f);
            for (int c = 0; c < 3; c++){
                float mu_F = sum_wF[c] * inv_W;
                float mu_B = sum_wB[c] * inv_W;
                float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
                if (a0 < 0.01f){
                    F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F));
                    B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
                } else {
                    F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
                    B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B));
                }
            }
            return;
        }

        float D = W + a0 * a0 + a1 * a1;
        float inv_D = 1.0f / D;
        float a0_inv_D = a0 * inv_D;
        float a1_inv_D = a1 * inv_D;

        for (int c = 0; c < 3; c++){
            float mu_F = sum_wF[c] * inv_W;
            float mu_B = sum_wB[c] * inv_W;
            float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
            F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + a0_inv_D * r));
            B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + a1_inv_D * r));
        }
        return;
    }

    int nb[4] = {
        max(0, x - 1) + y * w,
        min(w - 1, x + 1) + y * w,
        x + max(0, y - 1) * w,
        x + min(h - 1, y + 1) * w,
    };

    float W = 0.0f;
    float sum_wF[3] = {0.0f, 0.0f, 0.0f};
    float sum_wB[3] = {0.0f, 0.0f, 0.0f};

    for (int d = 0; d < 4; d++){
        int j = nb[d];
        float wj = regularization + gradient_weight * fabsf(a0 - alpha[j]);
        W += wj;
        for (int c = 0; c < 3; c++){
            sum_wF[c] += wj * F[j * 3 + c];
            sum_wB[c] += wj * B[j * 3 + c];
        }
    }

    float inv_W = 1.0f / W;

    if (a0 < 0.01f || a0 > 0.99f){
        float inv_Wp1 = 1.0f / (W + 1.0f);
        for (int c = 0; c < 3; c++){
            float mu_F = sum_wF[c] * inv_W;
            float mu_B = sum_wB[c] * inv_W;
            float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
            if (a0 < 0.01f){
                F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F));
                B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
            } else {
                F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
                B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B));
            }
        }
        return;
    }

    float D = W + a0 * a0 + a1 * a1;
    float inv_D = 1.0f / D;
    float a0_inv_D = a0 * inv_D;
    float a1_inv_D = a1 * inv_D;

    for (int c = 0; c < 3; c++){
        float mu_F = sum_wF[c] * inv_W;
        float mu_B = sum_wB[c] * inv_W;
        float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
        F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + a0_inv_D * r));
        B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + a1_inv_D * r));
    }
}
""",
    "ml_rb_half",
)

_ml_jacobi_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_jacobi(
    float *F,
    float *B,
    const float *F_prev,
    const float *B_prev,
    const float *image,
    const float *alpha,
    int w,
    int h,
    float regularization,
    float gradient_weight
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;

    int i = y * w + x;
    float a0 = alpha[i];
    float a1 = 1.0f - a0;

    int nb[4] = {
        max(0, x - 1) + y * w,
        min(w - 1, x + 1) + y * w,
        x + max(0, y - 1) * w,
        x + min(h - 1, y + 1) * w,
    };

    float W = 0.0f;
    float sum_wF[3] = {0.0f, 0.0f, 0.0f};
    float sum_wB[3] = {0.0f, 0.0f, 0.0f};

    for (int d = 0; d < 4; d++){
        int j = nb[d];
        float wj = regularization + gradient_weight * fabsf(a0 - alpha[j]);
        W += wj;
        for (int c = 0; c < 3; c++){
            sum_wF[c] += wj * F_prev[j * 3 + c];
            sum_wB[c] += wj * B_prev[j * 3 + c];
        }
    }

    float inv_W = 1.0f / W;

    if (a0 < 0.01f || a0 > 0.99f){
        float inv_Wp1 = 1.0f / (W + 1.0f);
        for (int c = 0; c < 3; c++){
            float mu_F = sum_wF[c] * inv_W;
            float mu_B = sum_wB[c] * inv_W;
            float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
            if (a0 < 0.01f){
                F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F));
                B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
            } else {
                F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
                B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B));
            }
        }
        return;
    }

    float D = W + a0 * a0 + a1 * a1;
    float inv_D = 1.0f / D;
    float a0_inv_D = a0 * inv_D;
    float a1_inv_D = a1 * inv_D;

    for (int c = 0; c < 3; c++){
        float mu_F = sum_wF[c] * inv_W;
        float mu_B = sum_wB[c] * inv_W;
        float r = image[i * 3 + c] - a0 * mu_F - a1 * mu_B;
        F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + a0_inv_D * r));
        B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + a1_inv_D * r));
    }
}
""",
    "ml_jacobi",
)

_ml_direct_jacobi_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_direct_jacobi(
    float *F,
    float *B,
    const float *F_prev,
    const float *B_prev,
    const float *image,
    const float *alpha,
    int w,
    int h,
    float regularization,
    float gradient_weight
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;

    int i = y * w + x;
    float a0 = alpha[i];
    float a1 = 1.0f - a0;

    float b00 = a0 * image[i * 3 + 0];
    float b01 = a0 * image[i * 3 + 1];
    float b02 = a0 * image[i * 3 + 2];
    float b10 = a1 * image[i * 3 + 0];
    float b11 = a1 * image[i * 3 + 1];
    float b12 = a1 * image[i * 3 + 2];

    int nb[4] = {
        max(0, x - 1) + y * w,
        min(w - 1, x + 1) + y * w,
        x + max(0, y - 1) * w,
        x + min(h - 1, y + 1) * w,
    };

    float W = 0.0f;
    for (int d = 0; d < 4; d++){
        int j = nb[d];
        float wj = regularization + gradient_weight * fabsf(a0 - alpha[j]);
        W += wj;
        b00 += wj * F_prev[j * 3 + 0];
        b01 += wj * F_prev[j * 3 + 1];
        b02 += wj * F_prev[j * 3 + 2];
        b10 += wj * B_prev[j * 3 + 0];
        b11 += wj * B_prev[j * 3 + 1];
        b12 += wj * B_prev[j * 3 + 2];
    }

    float a00 = a0 * a0 + W;
    float a11 = a1 * a1 + W;
    float a01 = a0 * a1;
    float inv_det = 1.0f / (a00 * a11 - a01 * a01);

    F[i * 3 + 0] = fmaxf(0.0f, fminf(1.0f, inv_det * (a11 * b00 - a01 * b10)));
    F[i * 3 + 1] = fmaxf(0.0f, fminf(1.0f, inv_det * (a11 * b01 - a01 * b11)));
    F[i * 3 + 2] = fmaxf(0.0f, fminf(1.0f, inv_det * (a11 * b02 - a01 * b12)));

    B[i * 3 + 0] = fmaxf(0.0f, fminf(1.0f, inv_det * (a00 * b10 - a01 * b00)));
    B[i * 3 + 1] = fmaxf(0.0f, fminf(1.0f, inv_det * (a00 * b11 - a01 * b01)));
    B[i * 3 + 2] = fmaxf(0.0f, fminf(1.0f, inv_det * (a00 * b12 - a01 * b02)));
}
""",
    "ml_direct_jacobi",
)

_ml_fused_opaque_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_fused_opaque(
    float *F,
    const float *F_prev,
    const float *image,
    int w,
    int h,
    int w_prev,
    int h_prev,
    float regularization
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;

    int i = y * w + x;
    int nx[4] = {max(0, x - 1), min(w - 1, x + 1), x, x};
    int ny[4] = {y, y, max(0, y - 1), min(h - 1, y + 1)};

    float inv_W = 1.0f / (4.0f * regularization);
    float inv_Wp1 = 1.0f / (4.0f * regularization + 1.0f);

    for (int c = 0; c < 3; c++){
        float sum_wF = 0.0f;
        for (int d = 0; d < 4; d++){
            int xp = min(w_prev - 1, nx[d] * w_prev / w);
            int yp = min(h_prev - 1, ny[d] * h_prev / h);
            sum_wF += regularization * F_prev[(yp * w_prev + xp) * 3 + c];
        }
        float mu_F = sum_wF * inv_W;
        float r = image[i * 3 + c] - mu_F;
        F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
    }
}
""",
    "ml_fused_opaque",
)

_ml_rb_opaque_half_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_rb_opaque_half(
    float *F,
    const float *image,
    int w,
    int h,
    float regularization,
    int parity
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;
    if (((x + y) & 1) != parity) return;

    int i = y * w + x;
    int nb[4] = {
        max(0, x - 1) + y * w,
        min(w - 1, x + 1) + y * w,
        x + max(0, y - 1) * w,
        x + min(h - 1, y + 1) * w,
    };

    float inv_W = 1.0f / (4.0f * regularization);
    float inv_Wp1 = 1.0f / (4.0f * regularization + 1.0f);

    for (int c = 0; c < 3; c++){
        float sum_wF = 0.0f;
        for (int d = 0; d < 4; d++){
            sum_wF += regularization * F[nb[d] * 3 + c];
        }
        float mu_F = sum_wF * inv_W;
        float r = image[i * 3 + c] - mu_F;
        F[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_F + r * inv_Wp1));
    }
}
""",
    "ml_rb_opaque_half",
)

_ml_fused_transparent_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_fused_transparent(
    float *B,
    const float *B_prev,
    const float *image,
    int w,
    int h,
    int w_prev,
    int h_prev,
    float regularization
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;

    int i = y * w + x;
    int nx[4] = {max(0, x - 1), min(w - 1, x + 1), x, x};
    int ny[4] = {y, y, max(0, y - 1), min(h - 1, y + 1)};

    float inv_W = 1.0f / (4.0f * regularization);
    float inv_Wp1 = 1.0f / (4.0f * regularization + 1.0f);

    for (int c = 0; c < 3; c++){
        float sum_wB = 0.0f;
        for (int d = 0; d < 4; d++){
            int xp = min(w_prev - 1, nx[d] * w_prev / w);
            int yp = min(h_prev - 1, ny[d] * h_prev / h);
            sum_wB += regularization * B_prev[(yp * w_prev + xp) * 3 + c];
        }
        float mu_B = sum_wB * inv_W;
        float r = image[i * 3 + c] - mu_B;
        B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
    }
}
""",
    "ml_fused_transparent",
)

_ml_rb_transparent_half_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void ml_rb_transparent_half(
    float *B,
    const float *image,
    int w,
    int h,
    float regularization,
    int parity
){
    int x = blockDim.x * blockIdx.x + threadIdx.x;
    int y = blockDim.y * blockIdx.y + threadIdx.y;
    if (x >= w || y >= h) return;
    if (((x + y) & 1) != parity) return;

    int i = y * w + x;
    int nb[4] = {
        max(0, x - 1) + y * w,
        min(w - 1, x + 1) + y * w,
        x + max(0, y - 1) * w,
        x + min(h - 1, y + 1) * w,
    };

    float inv_W = 1.0f / (4.0f * regularization);
    float inv_Wp1 = 1.0f / (4.0f * regularization + 1.0f);

    for (int c = 0; c < 3; c++){
        float sum_wB = 0.0f;
        for (int d = 0; d < 4; d++){
            sum_wB += regularization * B[nb[d] * 3 + c];
        }
        float mu_B = sum_wB * inv_W;
        float r = image[i * 3 + c] - mu_B;
        B[i * 3 + c] = fmaxf(0.0f, fminf(1.0f, mu_B + r * inv_Wp1));
    }
}
""",
    "ml_rb_transparent_half",
)

_initial_mean_partials_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void initial_mean_partials(
    const float *image,
    const float *alpha,
    float *partials,
    int n
){
    extern __shared__ float sums[];

    int tid = threadIdx.x;
    int gid = blockIdx.x * blockDim.x + tid;
    int stride = blockDim.x * gridDim.x;

    float fg_count = 0.0f;
    float bg_count = 0.0f;
    float fg0 = 0.0f;
    float fg1 = 0.0f;
    float fg2 = 0.0f;
    float bg0 = 0.0f;
    float bg1 = 0.0f;
    float bg2 = 0.0f;

    for (int i = gid; i < n; i += stride){
        float a = alpha[i];
        if (a > 0.9f){
            fg_count += 1.0f;
            fg0 += image[i * 3 + 0];
            fg1 += image[i * 3 + 1];
            fg2 += image[i * 3 + 2];
        }
        if (a < 0.1f){
            bg_count += 1.0f;
            bg0 += image[i * 3 + 0];
            bg1 += image[i * 3 + 1];
            bg2 += image[i * 3 + 2];
        }
    }

    sums[tid * 8 + 0] = fg_count;
    sums[tid * 8 + 1] = bg_count;
    sums[tid * 8 + 2] = fg0;
    sums[tid * 8 + 3] = fg1;
    sums[tid * 8 + 4] = fg2;
    sums[tid * 8 + 5] = bg0;
    sums[tid * 8 + 6] = bg1;
    sums[tid * 8 + 7] = bg2;
    __syncthreads();

    for (int offset = blockDim.x / 2; offset > 0; offset >>= 1){
        if (tid < offset){
            for (int k = 0; k < 8; k++){
                sums[tid * 8 + k] += sums[(tid + offset) * 8 + k];
            }
        }
        __syncthreads();
    }

    if (tid == 0){
        for (int k = 0; k < 8; k++){
            partials[blockIdx.x * 8 + k] = sums[k];
        }
    }
}
""",
    "initial_mean_partials",
)

_binary_mean_partials_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void binary_mean_partials(
    const float *image,
    const float *alpha,
    float *partials,
    int n,
    float expected_alpha
){
    extern __shared__ float sums[];

    int tid = threadIdx.x;
    int gid = blockIdx.x * blockDim.x + tid;
    int stride = blockDim.x * gridDim.x;

    float alpha_ok = 1.0f;
    float count = 0.0f;
    float sum0 = 0.0f;
    float sum1 = 0.0f;
    float sum2 = 0.0f;

    for (int i = gid; i < n; i += stride){
        if (alpha[i] != expected_alpha){
            alpha_ok = 0.0f;
        }
        count += 1.0f;
        sum0 += image[i * 3 + 0];
        sum1 += image[i * 3 + 1];
        sum2 += image[i * 3 + 2];
    }

    sums[tid * 5 + 0] = alpha_ok;
    sums[tid * 5 + 1] = count;
    sums[tid * 5 + 2] = sum0;
    sums[tid * 5 + 3] = sum1;
    sums[tid * 5 + 4] = sum2;
    __syncthreads();

    for (int offset = blockDim.x / 2; offset > 0; offset >>= 1){
        if (tid < offset){
            sums[tid * 5 + 0] = fminf(sums[tid * 5 + 0], sums[(tid + offset) * 5 + 0]);
            for (int k = 1; k < 5; k++){
                sums[tid * 5 + k] += sums[(tid + offset) * 5 + k];
            }
        }
        __syncthreads();
    }

    if (tid == 0){
        for (int k = 0; k < 5; k++){
            partials[blockIdx.x * 5 + k] = sums[k];
        }
    }
}
""",
    "binary_mean_partials",
)

_binary_alpha_flag_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void binary_alpha_flag(
    const float *alpha,
    int *flag,
    int n,
    float expected_alpha
){
    int gid = blockIdx.x * blockDim.x + threadIdx.x;
    int stride = blockDim.x * gridDim.x;
    for (int i = gid; i < n; i += stride){
        if (alpha[i] != expected_alpha){
            atomicExch(flag, 0);
            return;
        }
    }
}
""",
    "binary_alpha_flag",
)

_image_mean_partials_kernel = cp.RawKernel(
    r"""
extern "C" __global__
void image_mean_partials(
    const float *image,
    float *partials,
    int n
){
    extern __shared__ float sums[];

    int tid = threadIdx.x;
    int gid = blockIdx.x * blockDim.x + tid;
    int stride = blockDim.x * gridDim.x;

    float count = 0.0f;
    float sum0 = 0.0f;
    float sum1 = 0.0f;
    float sum2 = 0.0f;

    for (int i = gid; i < n; i += stride){
        count += 1.0f;
        sum0 += image[i * 3 + 0];
        sum1 += image[i * 3 + 1];
        sum2 += image[i * 3 + 2];
    }

    sums[tid * 4 + 0] = count;
    sums[tid * 4 + 1] = sum0;
    sums[tid * 4 + 2] = sum1;
    sums[tid * 4 + 3] = sum2;
    __syncthreads();

    for (int offset = blockDim.x / 2; offset > 0; offset >>= 1){
        if (tid < offset){
            for (int k = 0; k < 4; k++){
                sums[tid * 4 + k] += sums[(tid + offset) * 4 + k];
            }
        }
        __syncthreads();
    }

    if (tid == 0){
        for (int k = 0; k < 4; k++){
            partials[blockIdx.x * 4 + k] = sums[k];
        }
    }
}
""",
    "image_mean_partials",
)

_BLOCK = (32, 8)
_INITIAL_MEAN_THREADS = 256
_INITIAL_MEAN_MAX_BLOCKS = 65535


def _div_round_up(a: int, b: int) -> int:
    return (a + b - 1) // b


def _flatten_float32_view(array: NDArray[np.floating]) -> NDArray[np.float32]:
    if array.dtype == np.float32 and array.flags.c_contiguous:
        return array.reshape(-1)
    return np.ascontiguousarray(array, dtype=np.float32).reshape(-1)


def _host_alpha_all_expected(alpha: NDArray[np.floating], expected_alpha: float) -> bool:
    expected = np.float32(expected_alpha)
    if alpha.size != 0 and alpha[0, 0] != expected:
        return False
    if alpha.size != 0 and alpha[-1, -1] != expected:
        return False
    return bool(np.all(alpha == expected))


def _as_float32_device_flat(array):
    if isinstance(array, cp.ndarray):
        return cp.ascontiguousarray(array, dtype=cp.float32).reshape(-1)
    return cp.asarray(_flatten_float32_view(array))


def _compute_initial_means_device(image_flat, alpha_flat, n: int):
    blocks = min(_INITIAL_MEAN_MAX_BLOCKS, _div_round_up(n, _INITIAL_MEAN_THREADS))
    partials = cp.empty((blocks, 8), dtype=cp.float32)
    _initial_mean_partials_kernel(
        (blocks,),
        (_INITIAL_MEAN_THREADS,),
        (image_flat, alpha_flat, partials, n),
        shared_mem=_INITIAL_MEAN_THREADS * 8 * 4,
    )
    totals = partials.sum(axis=0, dtype=cp.float32)
    fg_mean = (totals[2:5] / cp.maximum(totals[0], np.float32(1.0))).astype(cp.float32)
    bg_mean = (totals[5:8] / cp.maximum(totals[1], np.float32(1.0))).astype(cp.float32)
    return fg_mean, bg_mean


def _check_binary_alpha_and_mean_device(image_flat, alpha_flat, n: int, expected_alpha: float):
    blocks = min(_INITIAL_MEAN_MAX_BLOCKS, _div_round_up(n, _INITIAL_MEAN_THREADS))
    partials = cp.empty((blocks, 5), dtype=cp.float32)
    _binary_mean_partials_kernel(
        (blocks,),
        (_INITIAL_MEAN_THREADS,),
        (image_flat, alpha_flat, partials, n, np.float32(expected_alpha)),
        shared_mem=_INITIAL_MEAN_THREADS * 5 * 4,
    )
    totals = partials.sum(axis=0, dtype=cp.float32)
    alpha_ok = bool((totals[0] > np.float32(0.5)).get())
    mean = (totals[2:5] / cp.maximum(totals[1], np.float32(1.0))).astype(cp.float32)
    return alpha_ok, mean


def _check_binary_alpha_device(alpha_flat, n: int, expected_alpha: float) -> bool:
    blocks = min(_INITIAL_MEAN_MAX_BLOCKS, _div_round_up(n, _INITIAL_MEAN_THREADS))
    flag = cp.empty(1, dtype=cp.int32)
    flag.fill(1)
    _binary_alpha_flag_kernel(
        (blocks,),
        (_INITIAL_MEAN_THREADS,),
        (alpha_flat, flag, n, np.float32(expected_alpha)),
    )
    return bool(flag.get()[0])


def _device_alpha_endpoints_match(alpha_flat, n: int, expected_alpha: float) -> bool:
    if n == 0:
        return True
    expected = np.float32(expected_alpha)
    endpoints = cp.asnumpy(alpha_flat[:1]) if n == 1 else cp.asnumpy(alpha_flat[[0, n - 1]])
    return bool(np.all(endpoints == expected))


def _compute_image_mean_device(image_flat, n: int):
    blocks = min(_INITIAL_MEAN_MAX_BLOCKS, _div_round_up(n, _INITIAL_MEAN_THREADS))
    partials = cp.empty((blocks, 4), dtype=cp.float32)
    _image_mean_partials_kernel(
        (blocks,),
        (_INITIAL_MEAN_THREADS,),
        (image_flat, partials, n),
        shared_mem=_INITIAL_MEAN_THREADS * 4 * 4,
    )
    totals = partials.sum(axis=0, dtype=cp.float32)
    return (totals[1:4] / cp.maximum(totals[0], np.float32(1.0))).astype(cp.float32)


def _constant_mean_result(
    fg_mean,
    bg_mean,
    h: int,
    w: int,
    return_background: bool,
    to_numpy: bool,
):
    F_device = cp.empty((h, w, 3), dtype=cp.float32)
    F_device[...] = fg_mean.reshape(1, 1, 3)
    if not return_background:
        if not to_numpy:
            return F_device
        return cp.asnumpy(F_device)

    B_device = cp.empty((h, w, 3), dtype=cp.float32)
    B_device[...] = bg_mean.reshape(1, 1, 3)
    if not to_numpy:
        return F_device, B_device
    return cp.asnumpy(F_device), cp.asnumpy(B_device)


def _resize(dst, src, w_src, h_src, w_dst, h_dst, depth):
    grid = (_div_round_up(w_dst, _BLOCK[0]), _div_round_up(h_dst, _BLOCK[1]))
    _resize_nearest_kernel(grid, _BLOCK, (dst, src, w_src, h_src, w_dst, h_dst, depth))


def _level_input_buffers(d_image, d_alpha, d_image_level, d_alpha_level, w0, h0, w, h):
    if w == w0 and h == h0:
        return d_image, d_alpha
    _resize(d_image_level, d_image, w0, h0, w, h, 3)
    _resize(d_alpha_level, d_alpha, w0, h0, w, h, 1)
    return d_image_level, d_alpha_level


def _run_red_black_sweep(F, B, image, alpha, w, h, eps, omega):
    grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
    _ml_rb_half_kernel(grid, _BLOCK, (F, B, image, alpha, w, h, eps, omega, 0))
    _ml_rb_half_kernel(grid, _BLOCK, (F, B, image, alpha, w, h, eps, omega, 1))


def _run_jacobi_iteration(F, B, F_prev, B_prev, image, alpha, w, h, eps, omega):
    grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
    _ml_jacobi_kernel(grid, _BLOCK, (F, B, F_prev, B_prev, image, alpha, w, h, eps, omega))


def _run_direct_jacobi_iteration(F, B, F_prev, B_prev, image, alpha, w, h, eps, omega):
    grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
    _ml_direct_jacobi_kernel(
        grid,
        _BLOCK,
        (F, B, F_prev, B_prev, image, alpha, w, h, eps, omega),
    )


def _run_opaque_sweep(F, image, w, h, eps):
    grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
    _ml_rb_opaque_half_kernel(grid, _BLOCK, (F, image, w, h, eps, 0))
    _ml_rb_opaque_half_kernel(grid, _BLOCK, (F, image, w, h, eps, 1))


def _run_transparent_sweep(B, image, w, h, eps):
    grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
    _ml_rb_transparent_half_kernel(grid, _BLOCK, (B, image, w, h, eps, 0))
    _ml_rb_transparent_half_kernel(grid, _BLOCK, (B, image, w, h, eps, 1))


def estimate_fb_ml(
    input_image: NDArray[np.float32],
    input_alpha: NDArray[np.float32],
    params: EstimatorParams,
    *,
    return_background: bool = True,
    to_numpy: bool = True,
) -> NDArray[np.float32] | tuple[NDArray[np.float32], NDArray[np.float32]]:
    h0, w0, depth = input_image.shape
    assert depth == 3

    schedule = compute_level_schedule(w0, h0, params)
    n = h0 * w0

    d_image = _as_float32_device_flat(input_image)
    d_alpha = _as_float32_device_flat(input_alpha)
    fg_mean, bg_mean = _compute_initial_means_device(d_image, d_alpha, n)
    if all(level.n_iter == 0 for level in schedule):
        return _constant_mean_result(fg_mean, bg_mean, h0, w0, return_background, to_numpy)

    # Pre-allocate at max size
    d_F = cp.empty(n * 3, dtype=cp.float32)
    d_B = cp.empty(n * 3, dtype=cp.float32)
    d_F_prev = cp.empty(n * 3, dtype=cp.float32)
    d_B_prev = cp.empty(n * 3, dtype=cp.float32)
    d_image_level = cp.empty(n * 3, dtype=cp.float32)
    d_alpha_level = cp.empty(n, dtype=cp.float32)

    # Initialize 1×1 with mean colors
    d_F_prev[:3] = cp.asarray(fg_mean)
    d_B_prev[:3] = cp.asarray(bg_mean)

    w_prev, h_prev = 1, 1
    eps = np.float32(params.regularization)
    omega = np.float32(params.gradient_weight)

    for level in schedule:
        w, h, n_iter = level.w, level.h, level.n_iter

        if n_iter == 0:
            _resize(d_F, d_F_prev, w_prev, h_prev, w, h, 3)
            _resize(d_B, d_B_prev, w_prev, h_prev, w, h, 3)
        else:
            d_image_current, d_alpha_current = _level_input_buffers(
                d_image,
                d_alpha,
                d_image_level,
                d_alpha_level,
                w0,
                h0,
                w,
                h,
            )
            grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))

            # First iteration: fused resize + iterate (reads from previous level's buffer)
            _ml_fused_resize_iterate_kernel(
                grid,
                _BLOCK,
                (
                    d_F,
                    d_B,
                    d_F_prev,
                    d_B_prev,
                    d_image_current,
                    d_alpha_current,
                    w,
                    h,
                    w_prev,
                    h_prev,
                    eps,
                    omega,
                ),
            )

            # Remaining iterations: in-place red-black sweeps.
            for _ in range(n_iter - 1):
                _run_red_black_sweep(d_F, d_B, d_image_current, d_alpha_current, w, h, eps, omega)

        d_F_prev, d_F = d_F, d_F_prev
        d_B_prev, d_B = d_B, d_B_prev

        # After loop: d_F_prev has the latest result
        w_prev, h_prev = w, h

    # d_F_prev has final result
    F_device = d_F_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not return_background:
        if not to_numpy:
            return F_device
        return cp.asnumpy(F_device)
    B_device = d_B_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not to_numpy:
        return F_device, B_device
    F_out = cp.asnumpy(F_device)
    B_out = cp.asnumpy(B_device)
    return F_out, B_out


def estimate_fb_ml_opaque(
    input_image: NDArray[np.float32],
    input_alpha: NDArray[np.float32],
    params: EstimatorParams,
    *,
    return_background: bool = True,
    to_numpy: bool = True,
) -> NDArray[np.float32] | tuple[NDArray[np.float32], NDArray[np.float32]]:
    h0, w0, depth = input_image.shape
    assert depth == 3

    schedule = compute_level_schedule(w0, h0, params)
    n = h0 * w0

    if isinstance(input_alpha, cp.ndarray):
        d_alpha = _as_float32_device_flat(input_alpha)
        if not isinstance(input_image, cp.ndarray) and not _device_alpha_endpoints_match(
            d_alpha, n, 1.0
        ):
            msg = "backend='gpu_opaque' requires alpha to be exactly 1 at every pixel"
            raise ValueError(msg)
        d_image = _as_float32_device_flat(input_image)
        alpha_ok, fg_mean = _check_binary_alpha_and_mean_device(d_image, d_alpha, n, 1.0)
        if not alpha_ok:
            msg = "backend='gpu_opaque' requires alpha to be exactly 1 at every pixel"
            raise ValueError(msg)
    else:
        if not _host_alpha_all_expected(input_alpha, 1.0):
            msg = "backend='gpu_opaque' requires alpha to be exactly 1 at every pixel"
            raise ValueError(msg)
        d_image = _as_float32_device_flat(input_image)
        fg_mean = _compute_image_mean_device(d_image, n)

    if all(level.n_iter == 0 for level in schedule):
        if return_background and to_numpy:
            F_device = cp.empty((h0, w0, 3), dtype=cp.float32)
            F_device[...] = fg_mean.reshape(1, 1, 3)
            return cp.asnumpy(F_device), np.zeros((h0, w0, 3), dtype=np.float32)
        bg_mean = cp.zeros(3, dtype=cp.float32)
        return _constant_mean_result(fg_mean, bg_mean, h0, w0, return_background, to_numpy)

    d_F = cp.empty(n * 3, dtype=cp.float32)
    d_F_prev = cp.empty(n * 3, dtype=cp.float32)
    d_image_level = cp.empty(n * 3, dtype=cp.float32)

    d_F_prev[:3] = fg_mean

    w_prev, h_prev = 1, 1
    eps = np.float32(params.regularization)

    for level in schedule:
        w, h, n_iter = level.w, level.h, level.n_iter

        if w == w0 and h == h0:
            d_image_current = d_image
        else:
            _resize(d_image_level, d_image, w0, h0, w, h, 3)
            d_image_current = d_image_level

        if n_iter == 0:
            _resize(d_F, d_F_prev, w_prev, h_prev, w, h, 3)
            d_F_prev, d_F = d_F, d_F_prev
        else:
            grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
            _ml_fused_opaque_kernel(
                grid,
                _BLOCK,
                (d_F, d_F_prev, d_image_current, w, h, w_prev, h_prev, eps),
            )
            d_F_prev, d_F = d_F, d_F_prev

            for _ in range(n_iter - 1):
                _run_opaque_sweep(d_F_prev, d_image_current, w, h, eps)

        w_prev, h_prev = w, h

    F_device = d_F_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not return_background:
        if not to_numpy:
            return F_device
        return cp.asnumpy(F_device)

    if not to_numpy:
        B_device = cp.empty_like(F_device)
        B_device.fill(0.0)
        return F_device, B_device
    return cp.asnumpy(F_device), np.zeros((h0, w0, 3), dtype=np.float32)


def estimate_fb_ml_transparent(
    input_image: NDArray[np.float32],
    input_alpha: NDArray[np.float32],
    params: EstimatorParams,
    *,
    return_background: bool = True,
    to_numpy: bool = True,
) -> NDArray[np.float32] | tuple[NDArray[np.float32], NDArray[np.float32]]:
    h0, w0, depth = input_image.shape
    assert depth == 3

    schedule = compute_level_schedule(w0, h0, params)
    n = h0 * w0

    if not return_background and to_numpy and not isinstance(input_alpha, cp.ndarray):
        if not _host_alpha_all_expected(input_alpha, 0.0):
            msg = "backend='gpu_transparent' requires alpha to be exactly 0 at every pixel"
            raise ValueError(msg)
        return np.zeros((h0, w0, 3), dtype=np.float32)

    if isinstance(input_alpha, cp.ndarray):
        d_alpha = _as_float32_device_flat(input_alpha)
        if not return_background:
            if not _check_binary_alpha_device(d_alpha, n, 0.0):
                msg = "backend='gpu_transparent' requires alpha to be exactly 0 at every pixel"
                raise ValueError(msg)
            if to_numpy:
                return np.zeros((h0, w0, 3), dtype=np.float32)
            F_device = cp.empty((h0, w0, 3), dtype=cp.float32)
            F_device.fill(0.0)
            return F_device

        if not isinstance(input_image, cp.ndarray) and not _device_alpha_endpoints_match(
            d_alpha, n, 0.0
        ):
            msg = "backend='gpu_transparent' requires alpha to be exactly 0 at every pixel"
            raise ValueError(msg)
        d_image = _as_float32_device_flat(input_image)
        alpha_ok, bg_mean = _check_binary_alpha_and_mean_device(d_image, d_alpha, n, 0.0)
        if not alpha_ok:
            msg = "backend='gpu_transparent' requires alpha to be exactly 0 at every pixel"
            raise ValueError(msg)
    else:
        if not _host_alpha_all_expected(input_alpha, 0.0):
            msg = "backend='gpu_transparent' requires alpha to be exactly 0 at every pixel"
            raise ValueError(msg)
        if not return_background:
            F_device = cp.empty((h0, w0, 3), dtype=cp.float32)
            F_device.fill(0.0)
            if not to_numpy:
                return F_device
            return cp.asnumpy(F_device)
        d_image = _as_float32_device_flat(input_image)
        bg_mean = _compute_image_mean_device(d_image, n)
    if all(level.n_iter == 0 for level in schedule):
        if to_numpy:
            B_device = cp.empty((h0, w0, 3), dtype=cp.float32)
            B_device[...] = bg_mean.reshape(1, 1, 3)
            return np.zeros((h0, w0, 3), dtype=np.float32), cp.asnumpy(B_device)
        return _constant_mean_result(
            cp.zeros(3, dtype=cp.float32),
            bg_mean,
            h0,
            w0,
            return_background,
            to_numpy,
        )

    F_device = None
    if not to_numpy:
        F_device = cp.empty((h0, w0, 3), dtype=cp.float32)
        F_device.fill(0.0)
    d_B = cp.empty(n * 3, dtype=cp.float32)
    d_B_prev = cp.empty(n * 3, dtype=cp.float32)
    d_image_level = cp.empty(n * 3, dtype=cp.float32)

    d_B_prev[:3] = bg_mean

    w_prev, h_prev = 1, 1
    eps = np.float32(params.regularization)

    for level in schedule:
        w, h, n_iter = level.w, level.h, level.n_iter

        if w == w0 and h == h0:
            d_image_current = d_image
        else:
            _resize(d_image_level, d_image, w0, h0, w, h, 3)
            d_image_current = d_image_level

        if n_iter == 0:
            _resize(d_B, d_B_prev, w_prev, h_prev, w, h, 3)
            d_B_prev, d_B = d_B, d_B_prev
        else:
            grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
            _ml_fused_transparent_kernel(
                grid,
                _BLOCK,
                (d_B, d_B_prev, d_image_current, w, h, w_prev, h_prev, eps),
            )
            d_B_prev, d_B = d_B, d_B_prev

            for _ in range(n_iter - 1):
                _run_transparent_sweep(d_B_prev, d_image_current, w, h, eps)

        w_prev, h_prev = w, h

    B_device = d_B_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not to_numpy:
        assert F_device is not None
        return F_device, B_device
    return np.zeros((h0, w0, 3), dtype=np.float32), cp.asnumpy(B_device)


def estimate_fb_ml_jacobi(
    input_image: NDArray[np.float32],
    input_alpha: NDArray[np.float32],
    params: EstimatorParams,
    *,
    return_background: bool = True,
    to_numpy: bool = True,
) -> NDArray[np.float32] | tuple[NDArray[np.float32], NDArray[np.float32]]:
    h0, w0, depth = input_image.shape
    assert depth == 3

    schedule = compute_level_schedule(w0, h0, params)
    n = h0 * w0

    d_image = _as_float32_device_flat(input_image)
    d_alpha = _as_float32_device_flat(input_alpha)
    fg_mean, bg_mean = _compute_initial_means_device(d_image, d_alpha, n)
    if all(level.n_iter == 0 for level in schedule):
        return _constant_mean_result(fg_mean, bg_mean, h0, w0, return_background, to_numpy)

    d_F = cp.empty(n * 3, dtype=cp.float32)
    d_B = cp.empty(n * 3, dtype=cp.float32)
    d_F_prev = cp.empty(n * 3, dtype=cp.float32)
    d_B_prev = cp.empty(n * 3, dtype=cp.float32)
    d_image_level = cp.empty(n * 3, dtype=cp.float32)
    d_alpha_level = cp.empty(n, dtype=cp.float32)

    d_F_prev[:3] = cp.asarray(fg_mean)
    d_B_prev[:3] = cp.asarray(bg_mean)

    w_prev, h_prev = 1, 1
    eps = np.float32(params.regularization)
    omega = np.float32(params.gradient_weight)

    for level in schedule:
        w, h, n_iter = level.w, level.h, level.n_iter

        if n_iter == 0:
            _resize(d_F, d_F_prev, w_prev, h_prev, w, h, 3)
            _resize(d_B, d_B_prev, w_prev, h_prev, w, h, 3)
            d_F_prev, d_F = d_F, d_F_prev
            d_B_prev, d_B = d_B, d_B_prev
        else:
            d_image_current, d_alpha_current = _level_input_buffers(
                d_image,
                d_alpha,
                d_image_level,
                d_alpha_level,
                w0,
                h0,
                w,
                h,
            )
            grid = (_div_round_up(w, _BLOCK[0]), _div_round_up(h, _BLOCK[1]))
            _ml_fused_resize_iterate_kernel(
                grid,
                _BLOCK,
                (
                    d_F,
                    d_B,
                    d_F_prev,
                    d_B_prev,
                    d_image_current,
                    d_alpha_current,
                    w,
                    h,
                    w_prev,
                    h_prev,
                    eps,
                    omega,
                ),
            )
            d_F_prev, d_F = d_F, d_F_prev
            d_B_prev, d_B = d_B, d_B_prev

            for _ in range(n_iter - 1):
                _run_jacobi_iteration(
                    d_F,
                    d_B,
                    d_F_prev,
                    d_B_prev,
                    d_image_current,
                    d_alpha_current,
                    w,
                    h,
                    eps,
                    omega,
                )
                d_F_prev, d_F = d_F, d_F_prev
                d_B_prev, d_B = d_B, d_B_prev

        w_prev, h_prev = w, h

    F_device = d_F_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not return_background:
        if not to_numpy:
            return F_device
        return cp.asnumpy(F_device)
    B_device = d_B_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not to_numpy:
        return F_device, B_device
    F_out = cp.asnumpy(F_device)
    B_out = cp.asnumpy(B_device)
    return F_out, B_out


def estimate_fb_ml_direct(
    input_image: NDArray[np.float32],
    input_alpha: NDArray[np.float32],
    params: EstimatorParams,
    *,
    return_background: bool = True,
    to_numpy: bool = True,
) -> NDArray[np.float32] | tuple[NDArray[np.float32], NDArray[np.float32]]:
    h0, w0, depth = input_image.shape
    assert depth == 3

    schedule = compute_level_schedule(w0, h0, params)
    n = h0 * w0

    d_image = _as_float32_device_flat(input_image)
    d_alpha = _as_float32_device_flat(input_alpha)
    fg_mean, bg_mean = _compute_initial_means_device(d_image, d_alpha, n)
    if all(level.n_iter == 0 for level in schedule):
        return _constant_mean_result(fg_mean, bg_mean, h0, w0, return_background, to_numpy)

    d_F = cp.empty(n * 3, dtype=cp.float32)
    d_B = cp.empty(n * 3, dtype=cp.float32)
    d_F_prev = cp.empty(n * 3, dtype=cp.float32)
    d_B_prev = cp.empty(n * 3, dtype=cp.float32)
    d_image_level = cp.empty(n * 3, dtype=cp.float32)
    d_alpha_level = cp.empty(n, dtype=cp.float32)

    d_F_prev[:3] = cp.asarray(fg_mean)
    d_B_prev[:3] = cp.asarray(bg_mean)

    w_prev, h_prev = 1, 1
    eps = np.float32(params.regularization)
    omega = np.float32(params.gradient_weight)

    for level in schedule:
        w, h, n_iter = level.w, level.h, level.n_iter

        _resize(d_F, d_F_prev, w_prev, h_prev, w, h, 3)
        _resize(d_B, d_B_prev, w_prev, h_prev, w, h, 3)
        d_F_prev, d_F = d_F, d_F_prev
        d_B_prev, d_B = d_B, d_B_prev

        if n_iter == 0:
            w_prev, h_prev = w, h
            continue

        d_image_current, d_alpha_current = _level_input_buffers(
            d_image,
            d_alpha,
            d_image_level,
            d_alpha_level,
            w0,
            h0,
            w,
            h,
        )
        for _ in range(n_iter):
            _run_direct_jacobi_iteration(
                d_F,
                d_B,
                d_F_prev,
                d_B_prev,
                d_image_current,
                d_alpha_current,
                w,
                h,
                eps,
                omega,
            )
            d_F_prev, d_F = d_F, d_F_prev
            d_B_prev, d_B = d_B, d_B_prev

        w_prev, h_prev = w, h

    F_device = d_F_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not return_background:
        if not to_numpy:
            return F_device
        return cp.asnumpy(F_device)
    B_device = d_B_prev[: h0 * w0 * 3].reshape(h0, w0, 3)
    if not to_numpy:
        return F_device, B_device
    F_out = cp.asnumpy(F_device)
    B_out = cp.asnumpy(B_device)
    return F_out, B_out
