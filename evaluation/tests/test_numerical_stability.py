from __future__ import annotations

import math
from fractions import Fraction

import numpy as np
import pytest

from fastmlfe2_eval.estimator import estimate_foreground
from fastmlfe2_eval.estimator._cpu import (
    _build_level_coefficients,
    _red_black_half_step,
    prepare_cpu_estimator_inputs,
)
from fastmlfe2_eval.patterns import list_pattern_families, make_pattern_case

FLT_TRUE_MIN = float(np.nextafter(np.float32(0.0), np.float32(1.0)))
FLT_MIN = float(np.finfo(np.float32).tiny)
DBL_TRUE_MIN = float(np.nextafter(np.float64(0.0), np.float64(1.0)))
DBL_MIN = float(np.finfo(np.float64).tiny)


def _exact_pixel_update_fraction(
    a0: float,
    a_nbs: tuple[float, float, float, float],
    img: float,
    f_nbs: tuple[float, float, float, float],
    b_nbs: tuple[float, float, float, float],
    eps: float,
    omega: float,
) -> tuple[float, float]:
    """Exact rational solution of the 2x2 local normal equations."""
    fa0 = Fraction(a0)
    fa1 = Fraction(1) - fa0
    feps = Fraction(eps)
    fomega = Fraction(omega)
    ws = [feps + fomega * abs(fa0 - Fraction(an)) for an in a_nbs]
    W = sum(ws, Fraction(0))
    mu_F = sum(w * Fraction(v) for w, v in zip(ws, f_nbs, strict=True)) / W
    mu_B = sum(w * Fraction(v) for w, v in zip(ws, b_nbs, strict=True)) / W
    r = Fraction(img) - fa0 * mu_F - fa1 * mu_B
    D = W + fa0 * fa0 + fa1 * fa1
    F_out = min(Fraction(1), max(Fraction(0), mu_F + (fa0 / D) * r))
    B_out = min(Fraction(1), max(Fraction(0), mu_B + (fa1 / D) * r))
    return float(F_out), float(B_out)


def _naive_cramer_pixel(
    a0: float,
    a_nbs: tuple[float, float, float, float],
    img: float,
    f_nbs: tuple[float, float, float, float],
    b_nbs: tuple[float, float, float, float],
    eps: float,
    omega: float,
    dtype: type[np.floating],
) -> tuple[float, float]:
    """PyMatting-style naive 2x2 Cramer's rule in the specified float dtype."""
    with np.errstate(all="ignore"):
        a = dtype(a0)
        a1 = dtype(1.0) - a
        e = dtype(eps)
        om = dtype(omega)
        W = dtype(0.0)
        sum_f = dtype(0.0)
        sum_b = dtype(0.0)
        for an, fn, bn in zip(a_nbs, f_nbs, b_nbs, strict=True):
            wj = dtype(e + dtype(om * dtype(abs(dtype(a - dtype(an))))))
            W = dtype(W + wj)
            sum_f = dtype(sum_f + dtype(wj * dtype(fn)))
            sum_b = dtype(sum_b + dtype(wj * dtype(bn)))
        a00 = dtype(dtype(a * a) + W)
        a01 = dtype(a * a1)
        a11 = dtype(dtype(a1 * a1) + W)
        b0 = dtype(dtype(a * dtype(img)) + sum_f)
        b1 = dtype(dtype(a1 * dtype(img)) + sum_b)
        det = dtype(dtype(a00 * a11) - dtype(a01 * a01))
        F = dtype(dtype(dtype(a11 * b0) - dtype(a01 * b1)) / det)
        B = dtype(dtype(dtype(a00 * b1) - dtype(a01 * b0)) / det)
        return float(F), float(B)


def _ideal_pixel_np(
    a0: float,
    a_nbs: tuple[float, float, float, float],
    img: float,
    f_nbs: tuple[float, float, float, float],
    b_nbs: tuple[float, float, float, float],
    eps: float,
    omega: float,
    dtype: type[np.floating],
) -> tuple[float, float]:
    """Reference Python implementation of the Ideal IEEE 754 algorithm in any float dtype."""
    finfo = np.finfo(dtype)
    min_normal = dtype(finfo.tiny)
    max_val = dtype(finfo.max)
    huge_thresh = dtype(max_val / dtype(16.0))

    def clamp01(x):
        return dtype(0.0) if not (x > dtype(0.0)) else (x if x < dtype(1.0) else dtype(1.0))

    def s_ratio(wa, wb):
        s = dtype(wa + wb)
        if s == dtype(0.0):
            return dtype(0.5)
        return dtype(wb / s) if wb <= wa else dtype(-dtype(wa / s))

    def s_lerp(x, y, st):
        neg = bool(np.signbit(st))
        base = y if neg else x
        other = x if neg else y
        return dtype(dtype(abs(st) * dtype(other - base)) + base)

    eps_s = dtype(eps)
    omega_s = dtype(omega)
    inv_scale_up = dtype(1.0)
    hi_param = max(eps_s, omega_s)
    if hi_param > dtype(0.0) and hi_param < min_normal:
        s_up = dtype(math.ldexp(1.0, int(finfo.nmant) + 3))
        eps_s = dtype(eps_s * s_up)
        omega_s = dtype(omega_s * s_up)
        inv_scale_up = dtype(dtype(1.0) / s_up)

    a = clamp01(dtype(a0))
    a1 = dtype(dtype(1.0) - a)
    ts = [dtype(omega_s * dtype(abs(dtype(a - clamp01(dtype(an)))))) for an in a_nbs]
    hi = max(eps_s, max(ts))
    if hi == dtype(0.0):
        u0 = u1 = u2 = u3 = dtype(1.0)
    else:
        eps_n = dtype(eps_s / hi)
        u0, u1, u2, u3 = (dtype(eps_n + dtype(t / hi)) for t in ts)
    u01 = dtype(u0 + u1)
    u23 = dtype(u2 + u3)
    U = dtype(u01 + u23)
    t01 = s_ratio(u0, u1)
    t23 = s_ratio(u2, u3)
    t0123 = s_ratio(u01, u23)

    q = dtype(dtype(a * a) + dtype(a1 * a1))
    if inv_scale_up != dtype(1.0):
        W_true = dtype(dtype(hi * inv_scale_up) * U)
        inv_D = dtype(dtype(1.0) / dtype(W_true + q))
        gF, gB = dtype(a * inv_D), dtype(a1 * inv_D)
    elif hi <= huge_thresh:
        inv_D = dtype(dtype(1.0) / dtype(dtype(hi * U) + q))
        gF, gB = dtype(a * inv_D), dtype(a1 * inv_D)
    else:
        inv_Ds = dtype(dtype(1.0) / dtype(U + dtype(q / hi)))
        gF = dtype(dtype(a / hi) * inv_Ds)
        gB = dtype(dtype(a1 / hi) * inv_Ds)

    fl, fr, fu, fd = (dtype(v) for v in f_nbs)
    bl, br, bu, bd = (dtype(v) for v in b_nbs)
    mu_F = s_lerp(s_lerp(fl, fr, t01), s_lerp(fu, fd, t23), t0123)
    mu_B = s_lerp(s_lerp(bl, br, t01), s_lerp(bu, bd, t23), t0123)
    I_val = dtype(img)
    r = dtype(dtype(a * dtype(I_val - mu_F)) + dtype(a1 * dtype(I_val - mu_B)))
    return float(clamp01(dtype(dtype(gF * r) + mu_F))), float(clamp01(dtype(dtype(gB * r) + mu_B)))


def _run_center_pixel_cpp(
    a0: float,
    a_nbs: tuple[float, float, float, float],
    img: float,
    f_nbs: tuple[float, float, float, float],
    b_nbs: tuple[float, float, float, float],
    eps: float,
    omega: float,
    dtype=np.float32,
) -> tuple[float, float]:
    """Evaluate a single 3x3 center pixel (1, 1) red update via the C++ kernel."""
    alpha = np.full((3, 3), a0, dtype=dtype)
    alpha[1, 0], alpha[1, 2], alpha[0, 1], alpha[2, 1] = a_nbs
    F = np.zeros((3, 3, 3), dtype=dtype)
    B = np.zeros((3, 3, 3), dtype=dtype)
    for (y, x), fv, bv in zip([(1, 0), (1, 2), (0, 1), (2, 1)], f_nbs, b_nbs, strict=True):
        F[y, x, :] = fv
        B[y, x, :] = bv
    image = np.full((3, 3, 3), img, dtype=dtype)
    coeffs = np.empty((3, 3, 5), dtype=dtype)
    _build_level_coefficients(alpha, float(eps), float(omega), coeffs)
    _red_black_half_step(F, B, image, alpha, coeffs, 0)
    return float(F[1, 1, 0]), float(B[1, 1, 0])


# ---------------------------------------------------------------------------
# 1. Extreme regularization & gradient_weight sweep vs exact Fraction & f64
# ---------------------------------------------------------------------------

EXTREME_EPSILONS = [
    FLT_TRUE_MIN,
    1e-40,
    2e-39,
    1e-38,
    1e-20,
    1e-9,
    1e-5,
    5e-3,
    1e10,
    1e20,
    1e37,
    3e38,
]
EXTREME_OMEGAS = [0.0, 1e-40, 1.0, 1e38]


@pytest.mark.parametrize("eps", EXTREME_EPSILONS)
@pytest.mark.parametrize("omega", EXTREME_OMEGAS)
def test_extreme_weights_single_pixel_matches_exact_fraction(eps: float, omega: float):
    eps_f32 = float(np.float32(eps))
    omega_f32 = float(np.float32(omega))
    a0 = float(np.float32(0.37))
    a_nbs = tuple(float(np.float32(v)) for v in (0.12, 0.85, 0.37, 0.61))
    img = float(np.float32(0.54))
    f_nbs = tuple(float(np.float32(v)) for v in (0.82, 0.25, 0.63, 0.44))
    b_nbs = tuple(float(np.float32(v)) for v in (0.15, 0.71, 0.33, 0.58))

    exact_f, exact_b = _exact_pixel_update_fraction(
        a0, a_nbs, img, f_nbs, b_nbs, eps_f32, omega_f32
    )
    f32_f, f32_b = _run_center_pixel_cpp(
        a0, a_nbs, img, f_nbs, b_nbs, eps_f32, omega_f32, np.float32
    )
    f64_f, f64_b = _run_center_pixel_cpp(
        a0, a_nbs, img, f_nbs, b_nbs, eps_f32, omega_f32, np.float64
    )

    assert math.isfinite(f32_f) and 0.0 <= f32_f <= 1.0
    assert math.isfinite(f32_b) and 0.0 <= f32_b <= 1.0
    assert math.isfinite(f64_f) and 0.0 <= f64_f <= 1.0
    assert math.isfinite(f64_b) and 0.0 <= f64_b <= 1.0
    assert abs(f64_f - exact_f) < 1e-14
    assert abs(f64_b - exact_b) < 1e-14
    # Subnormal omega=1e-40 with eps=1e-45 has ~14-bit subnormal mantissa in float32; still < 1e-3,
    # and for all normal regimes < 1e-6.
    tol = 5e-4 if (0.0 < max(eps_f32, omega_f32) < float(np.finfo(np.float32).tiny)) else 1e-6
    assert abs(f32_f - exact_f) < tol
    assert abs(f32_b - exact_b) < tol


@pytest.mark.parametrize("eps", EXTREME_EPSILONS)
@pytest.mark.parametrize("omega", EXTREME_OMEGAS)
def test_extreme_weights_multilevel_finite_bounded_and_matches_f64(eps: float, omega: float):
    rng = np.random.default_rng(123)
    image = rng.random((16, 16, 3)).astype(np.float32)
    alpha = rng.random((16, 16)).astype(np.float32)
    eps_f32 = float(np.float32(eps))
    omega_f32 = float(np.float32(omega))

    F32, B32 = estimate_foreground(
        image,
        alpha,
        regularization=eps_f32,
        gradient_weight=omega_f32,
        backend="cpu",
        return_background=True,
    )
    F64, B64 = estimate_foreground(
        image,
        alpha,
        regularization=eps_f32,
        gradient_weight=omega_f32,
        backend="cpu_f64",
        return_background=True,
    )

    assert np.all(np.isfinite(F32)) and np.all(np.isfinite(B32))
    assert np.all((F32 >= 0.0) & (F32 <= 1.0))
    assert np.all((B32 >= 0.0) & (B32 <= 1.0))
    assert np.all(np.isfinite(F64)) and np.all(np.isfinite(B64))
    assert np.all((F64 >= 0.0) & (F64 <= 1.0))
    assert np.all((B64 >= 0.0) & (B64 <= 1.0))

    # For normal weights f32 closely tracks f64 across the full multilevel pyramid
    tol = 5e-3 if (0.0 < max(eps_f32, omega_f32) < float(np.finfo(np.float32).tiny)) else 1e-4
    np.testing.assert_allclose(F32, F64, atol=tol)
    np.testing.assert_allclose(B32, B64, atol=tol)


# ---------------------------------------------------------------------------
# 2. Head-to-head vs naive Cramer & PyMatting
# ---------------------------------------------------------------------------


def test_head_to_head_naive_cramer_fails_where_ideal_succeeds():
    a0 = float(np.float32(0.42))
    a_nbs = (a0, a0, a0, a0)
    img = float(np.float32(0.55))
    f_nbs = (0.8, 0.6, 0.7, 0.9)
    b_nbs = (0.2, 0.1, 0.3, 0.2)

    # Catastrophic cancellation at eps=1e-5 (PyMatting's default!): naive Cramer drifts > 1e-4
    exact_f, exact_b = _exact_pixel_update_fraction(a0, a_nbs, img, f_nbs, b_nbs, 1e-5, 0.0)
    cramer_f, cramer_b = _naive_cramer_pixel(a0, a_nbs, img, f_nbs, b_nbs, 1e-5, 0.0, np.float32)
    ideal_f, ideal_b = _run_center_pixel_cpp(a0, a_nbs, img, f_nbs, b_nbs, 1e-5, 0.0, np.float32)
    assert max(abs(cramer_f - exact_f), abs(cramer_b - exact_b)) > 1e-4
    assert max(abs(ideal_f - exact_f), abs(ideal_b - exact_b)) < 1e-6

    # Complete breakdown (NaN / Inf / total collapse) at 1e-9, 1e20, 3e38
    for bad_eps in (1e-9, 1e20, 3e38):
        eps_f32 = float(np.float32(bad_eps))
        ex_f, ex_b = _exact_pixel_update_fraction(a0, a_nbs, img, f_nbs, b_nbs, eps_f32, 0.0)
        cr_f, cr_b = _naive_cramer_pixel(a0, a_nbs, img, f_nbs, b_nbs, eps_f32, 0.0, np.float32)
        id_f, id_b = _run_center_pixel_cpp(a0, a_nbs, img, f_nbs, b_nbs, eps_f32, 0.0, np.float32)

        cramer_broken = (
            not math.isfinite(cr_f)
            or not math.isfinite(cr_b)
            or max(abs(cr_f - ex_f), abs(cr_b - ex_b)) > 0.1
        )
        assert cramer_broken, f"expected naive Cramer failure at eps={bad_eps}, got {(cr_f, cr_b)}"
        assert max(abs(id_f - ex_f), abs(id_b - ex_b)) < 1e-6


def test_head_to_head_vs_pymatting_ml_extreme_eps():
    from pymatting.foreground.estimate_foreground_ml import estimate_foreground_ml

    rng = np.random.default_rng(9)
    image = rng.random((16, 16, 3)).astype(np.float32)
    alpha = np.full((16, 16), 0.5, dtype=np.float32)
    alpha[:4, :] = 1.0
    alpha[-4:, :] = 0.0

    for bad_eps in (1e-20, 1e-9, 3e38):
        eps_f32 = float(np.float32(bad_eps))
        F_ideal, B_ideal = estimate_foreground(
            image,
            alpha,
            regularization=eps_f32,
            gradient_weight=0.0,
            backend="cpu",
            return_background=True,
        )
        F_ref, B_ref = estimate_foreground(
            image,
            alpha,
            regularization=eps_f32,
            gradient_weight=0.0,
            backend="cpu_f64",
            return_background=True,
        )
        assert np.all(np.isfinite(F_ideal)) and np.all(np.isfinite(B_ideal))
        np.testing.assert_allclose(F_ideal, F_ref, atol=1e-5)
        np.testing.assert_allclose(B_ideal, B_ref, atol=1e-5)

        try:
            pm_F, pm_B = estimate_foreground_ml(
                image, alpha, regularization=eps_f32, gradient_weight=0.0, return_background=True
            )
            pm_bad = (
                not np.all(np.isfinite(pm_F))
                or not np.all(np.isfinite(pm_B))
                or float(np.max(np.abs(pm_F.astype(np.float64) - F_ref))) > 1e-2
            )
        except ZeroDivisionError:
            pm_bad = True
        assert pm_bad, f"expected PyMatting breakdown at eps={bad_eps}"


# ---------------------------------------------------------------------------
# 3. Bit-for-bit constant-field preservation across 100 iterations
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("eps", [1e-40, 1e-20, 1e-5, 5e-3, 1.0, 1e20, 3e38])
def test_bit_for_bit_constant_field_preservation_100_iterations(eps: float):
    rng = np.random.default_rng(77)
    extreme_alphas = np.array(
        [0.0, 2.0**-25, 0.00999, 0.01, 0.5, 0.99, 0.99001, 1.0],
        dtype=np.float32,
    )
    alpha = np.tile(extreme_alphas, (8, 1))
    alpha = np.ascontiguousarray(alpha, dtype=np.float32)

    coeffs = np.empty((8, 8, 5), dtype=np.float32)
    _build_level_coefficients(alpha, float(np.float32(eps)), float(np.float32(0.1)), coeffs)

    for c_val in rng.random(5).astype(np.float32):
        F = np.full((8, 8, 3), c_val, dtype=np.float32)
        B = np.full((8, 8, 3), c_val, dtype=np.float32)
        image = np.full((8, 8, 3), c_val, dtype=np.float32)
        F_init = F.copy()
        B_init = B.copy()

        for _ in range(100):
            _red_black_half_step(F, B, image, alpha, coeffs, 0)
            _red_black_half_step(F, B, image, alpha, coeffs, 1)

        np.testing.assert_array_equal(F, F_init)
        np.testing.assert_array_equal(B, B_init)


# ---------------------------------------------------------------------------
# 4. Strict convex-hull preservation across 1 : 10^10 weight ratios
# ---------------------------------------------------------------------------


def test_strict_convex_hull_preservation_extreme_weight_ratios():
    # alpha=0 at center => gF=0 => F_out = mu_F directly.
    # Left neighbor has alpha=1 => w0 = 1e-10 + 1.0 ≈ 1.0; other 3 have alpha=0 => w = 1e-10.
    # Weight ratio = 1 : 10^10!
    alpha = np.zeros((3, 3), dtype=np.float32)
    alpha[1, 0] = 1.0
    coeffs = np.empty((3, 3, 5), dtype=np.float32)
    _build_level_coefficients(alpha, 1e-10, 1.0, coeffs)

    rng = np.random.default_rng(314)
    pairs = [
        (0.0, 1.0),
        (1.0, 0.0),
        (0.3, float(np.nextafter(np.float32(0.3), np.float32(1.0)))),
        (float(np.nextafter(np.float32(1.0), np.float32(0.0))), 1.0),
        (1e-7, 2e-7),
    ] + [(float(rng.random()), float(rng.random())) for _ in range(50)]

    image = np.zeros((3, 3, 3), dtype=np.float32)
    for v_heavy, v_light in pairs:
        vh = np.float32(v_heavy)
        vl = np.float32(v_light)
        F = np.full((3, 3, 3), vl, dtype=np.float32)
        F[1, 0, :] = vh
        B = np.zeros((3, 3, 3), dtype=np.float32)
        _red_black_half_step(F, B, image, alpha, coeffs, 0)
        lo, hi = min(vh, vl), max(vh, vl)
        val = F[1, 1, 0]
        assert lo <= val <= hi, f"convex hull violated: {val} not in [{lo}, {hi}]"


# ---------------------------------------------------------------------------
# 5. Smooth continuity across alpha = 0.01 and 0.99 (no jump discontinuity)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("center", [0.01, 0.99])
def test_smooth_continuity_across_former_thresholds(center: float):
    alphas = np.linspace(center - 0.002, center + 0.002, 41, dtype=np.float32)
    f_vals = []
    b_vals = []
    for a in alphas:
        fv, bv = _run_center_pixel_cpp(
            float(a),
            (float(a), float(a), float(a), float(a)),
            0.55,
            (0.9, 0.85, 0.88, 0.92),
            (0.1, 0.15, 0.12, 0.08),
            5e-3,
            0.1,
            np.float32,
        )
        f_vals.append(fv)
        b_vals.append(bv)

    f_diffs = np.abs(np.diff(f_vals))
    b_diffs = np.abs(np.diff(b_vals))
    # Every 1e-4 step in alpha produces a tiny smooth change (< 5e-4), with no jump at 0.01 / 0.99
    assert float(np.max(f_diffs)) < 5e-4
    assert float(np.max(b_diffs)) < 5e-4


# ---------------------------------------------------------------------------
# 6. Float32 vs Float64 agreement on synthetic patterns + float16 simulation
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("family", list_pattern_families())
def test_f32_vs_f64_agreement_on_synthetic_patterns(family: str):
    case = make_pattern_case(family, 32, 32)
    F32, B32 = estimate_foreground(case.image, case.alpha, backend="cpu", return_background=True)
    F64, B64 = estimate_foreground(
        case.image, case.alpha, backend="cpu_f64", return_background=True
    )
    np.testing.assert_allclose(F32, F64, atol=1e-4)
    np.testing.assert_allclose(B32, B64, atol=1e-4)


def test_float16_ideal_vs_naive_cramer():
    a0 = float(np.float16(0.4))
    a_nbs = (a0, a0, a0, a0)
    img = float(np.float16(0.55))
    f_nbs = tuple(float(np.float16(v)) for v in (0.8, 0.6, 0.7, 0.9))
    b_nbs = tuple(float(np.float16(v)) for v in (0.2, 0.1, 0.3, 0.2))

    # Even at modest eps=1e-3 or eps=200, naive Cramer in float16 breaks (NaN/Inf/collapse),
    # whereas the Ideal formula stays finite and accurate from subnormal 6e-8 up to 6e4!
    for eps in (6e-8, 1e-4, 1e-3, 1e-1, 200.0, 60000.0):
        eps_f16 = float(np.float16(eps))
        ex_f, ex_b = _exact_pixel_update_fraction(a0, a_nbs, img, f_nbs, b_nbs, eps_f16, 0.0)
        id_f, id_b = _ideal_pixel_np(a0, a_nbs, img, f_nbs, b_nbs, eps_f16, 0.0, np.float16)
        assert math.isfinite(id_f) and 0.0 <= id_f <= 1.0
        assert math.isfinite(id_b) and 0.0 <= id_b <= 1.0
        assert abs(id_f - ex_f) < 5e-3
        assert abs(id_b - ex_b) < 5e-3

    # Verify naive Cramer actually fails in float16 at eps=200.0 (overflows det) and eps=6e-8
    for fail_eps in (6e-8, 200.0):
        cr_f, cr_b = _naive_cramer_pixel(
            a0, a_nbs, img, f_nbs, b_nbs, float(np.float16(fail_eps)), 0.0, np.float16
        )
        assert not (math.isfinite(cr_f) and math.isfinite(cr_b))


# ---------------------------------------------------------------------------
# 7. NaN / Inf / out-of-range alpha / invalid parameter / mismatched shape guards
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("backend", ["cpu", "cpu_f64"])
@pytest.mark.parametrize("bad_val", [math.nan, math.inf, -math.inf])
def test_non_finite_image_and_alpha_rejected(backend: str, bad_val: float):
    image = np.full((8, 8, 3), 0.5, dtype=np.float32)
    alpha = np.full((8, 8), 0.5, dtype=np.float32)

    bad_image = image.copy()
    bad_image[3, 4, 1] = bad_val
    with pytest.raises(ValueError, match="finite"):
        estimate_foreground(bad_image, alpha, backend=backend)

    bad_alpha = alpha.copy()
    bad_alpha[2, 5] = bad_val
    with pytest.raises(ValueError, match="finite"):
        estimate_foreground(image, bad_alpha, backend=backend)


@pytest.mark.parametrize("backend", ["cpu", "cpu_f64"])
def test_out_of_range_finite_alpha_sanitized_cleanly(backend: str):
    rng = np.random.default_rng(5)
    image = rng.random((16, 16, 3)).astype(np.float32)
    alpha_oob = (rng.random((16, 16)) * 2.0 - 0.5).astype(np.float32)  # [-0.5, 1.5]
    alpha_clipped = np.clip(alpha_oob, 0.0, 1.0)

    F_oob, B_oob = estimate_foreground(image, alpha_oob, backend=backend, return_background=True)
    F_clp, B_clp = estimate_foreground(
        image, alpha_clipped, backend=backend, return_background=True
    )
    np.testing.assert_array_equal(F_oob, F_clp)
    np.testing.assert_array_equal(B_oob, B_clp)


def test_invalid_parameter_and_shape_guards():
    image = np.full((8, 8, 3), 0.5, dtype=np.float32)
    alpha = np.full((8, 8), 0.5, dtype=np.float32)

    # Underflows float32 to 0.0 on cpu backend
    with pytest.raises(ValueError, match="regularization underflows or overflows float32"):
        estimate_foreground(image, alpha, regularization=1e-46, backend="cpu")

    # Overflows float32 to inf on cpu backend
    with pytest.raises(ValueError, match="regularization underflows or overflows float32"):
        estimate_foreground(image, alpha, regularization=1e40, backend="cpu")
    with pytest.raises(ValueError, match="gradient_weight overflows float32"):
        estimate_foreground(image, alpha, gradient_weight=1e40, backend="cpu")

    # Shape guards
    with pytest.raises(ValueError, match="image must be h×w×3"):
        estimate_foreground(np.zeros((8, 8, 4), dtype=np.float32), alpha, backend="cpu")
    with pytest.raises(ValueError, match="alpha must be h×w"):
        estimate_foreground(image, np.zeros((8, 8, 1), dtype=np.float32), backend="cpu")
    with pytest.raises(ValueError, match="shape mismatch"):
        estimate_foreground(image, np.zeros((8, 9), dtype=np.float32), backend="cpu")
    with pytest.raises(ValueError, match="non-empty"):
        estimate_foreground(
            np.zeros((0, 0, 3), dtype=np.float32),
            np.zeros((0, 0), dtype=np.float32),
            backend="cpu",
        )


# ---------------------------------------------------------------------------
# 8. Adversarial audit regressions (mixed subnormal, cast-before-finite,
#    ±DBL_MAX initial mean invariance, FTZ/DAZ + SSE + OpenMP determinism)
# ---------------------------------------------------------------------------


def test_mixed_regime_subnormal_lift_f32_and_f64():
    # f32: eps = FLT_TRUE_MIN, omega = FLT_MIN, |da| = 0.49 * 2^-23
    # Without mixed-regime lift, omega * |da| flushes to 0 -> 8.185% error!
    a0_f32 = float(np.float32(0.0))
    da_f32 = float(np.float32(0.49 * 2.0**-23))
    a_nbs_f32 = (da_f32, a0_f32, a0_f32, a0_f32)
    f_nbs_f32 = (1.0, 0.0, 0.0, 0.0)
    b_nbs_f32 = (0.2, 0.8, 0.4, 0.6)
    img_f32 = float(np.float32(0.5))

    exact_f32, exact_b32 = _exact_pixel_update_fraction(
        a0_f32, a_nbs_f32, img_f32, f_nbs_f32, b_nbs_f32, FLT_TRUE_MIN, FLT_MIN
    )
    got_f32, got_b32 = _run_center_pixel_cpp(
        a0_f32, a_nbs_f32, img_f32, f_nbs_f32, b_nbs_f32, FLT_TRUE_MIN, FLT_MIN, np.float32
    )
    assert abs(got_f32 - exact_f32) < 1e-6
    assert abs(got_b32 - exact_b32) < 1e-6

    # f64 equivalent: eps = DBL_TRUE_MIN, omega = DBL_MIN, |da| = 0.49 * 2^-52
    a0_f64 = 0.0
    da_f64 = 0.49 * 2.0**-52
    a_nbs_f64 = (da_f64, a0_f64, a0_f64, a0_f64)
    exact_f64, exact_b64 = _exact_pixel_update_fraction(
        a0_f64, a_nbs_f64, 0.5, f_nbs_f32, b_nbs_f32, DBL_TRUE_MIN, DBL_MIN
    )
    got_f64, got_b64 = _run_center_pixel_cpp(
        a0_f64, a_nbs_f64, 0.5, f_nbs_f32, b_nbs_f32, DBL_TRUE_MIN, DBL_MIN, np.float64
    )
    assert abs(got_f64 - exact_f64) < 1e-14
    assert abs(got_b64 - exact_b64) < 1e-14


def test_float64_overflow_to_f32_inf_rejected():
    image_f64 = np.full((8, 8, 3), 0.5, dtype=np.float64)
    image_f64[2, 3, 1] = 1e100
    alpha_f64 = np.full((8, 8), 0.5, dtype=np.float64)

    # Direct float64 to cpu raises ValueError (dtype guard)
    with pytest.raises(ValueError):
        estimate_foreground(image_f64, alpha_f64, backend="cpu")

    # Explicit conversion to float32 overflows 1e100 -> inf, rejected as non-finite
    with np.errstate(over="ignore"):
        im_f32, al_f32 = prepare_cpu_estimator_inputs(image_f64, alpha_f64)
    with pytest.raises(ValueError, match="finite"):
        estimate_foreground(im_f32, al_f32, backend="cpu")

    # Direct float64 to gpu casts before finiteness check -> rejected with ValueError
    with pytest.raises(ValueError, match="finite"):
        estimate_foreground(image_f64, alpha_f64, backend="gpu")

    # Also test alpha overflow to inf
    alpha_big = np.full((8, 8), 0.5, dtype=np.float64)
    alpha_big[1, 1] = 1e100
    with pytest.raises(ValueError, match="finite"):
        estimate_foreground(np.full((8, 8, 3), 0.5, dtype=np.float64), alpha_big, backend="gpu")


def test_mixed_dbl_max_initial_mean_order_invariance():
    dbl_max = float(np.finfo(np.float64).max)
    alpha = np.ones((2, 2), dtype=np.float64)
    orders = [
        [dbl_max, dbl_max, -dbl_max, -dbl_max],
        [dbl_max, -dbl_max, dbl_max, -dbl_max],
        [-dbl_max, -dbl_max, dbl_max, dbl_max],
        [-dbl_max, dbl_max, -dbl_max, dbl_max],
    ]
    results = []
    for vals in orders:
        img = np.zeros((2, 2, 3), dtype=np.float64)
        for idx, v in enumerate(vals):
            img[idx // 2, idx % 2, :] = v
        F, B = estimate_foreground(
            img,
            alpha,
            backend="cpu_f64",
            n_small_iterations=0,
            n_big_iterations=0,
            return_background=True,
        )
        assert np.all(np.isfinite(F)) and np.all(np.isfinite(B))
        results.append((F, B))

    for F, B in results[1:]:
        np.testing.assert_array_equal(F, results[0][0])
        np.testing.assert_array_equal(B, results[0][1])


def test_centered_vertical_step_large_accuracy_and_determinism():
    # 160x160 = 25600 >= 16384 triggers OpenMP + SSE-RGB + ScopedFTZDAZ
    case = make_pattern_case("centered_vertical_step", 160, 160)
    im32 = np.ascontiguousarray(case.image, dtype=np.float32)
    al32 = np.ascontiguousarray(case.alpha, dtype=np.float32)

    F32_a, B32_a = estimate_foreground(im32, al32, backend="cpu", return_background=True)
    F32_b, B32_b = estimate_foreground(im32, al32, backend="cpu", return_background=True)
    F64, B64 = estimate_foreground(im32, al32, backend="cpu_f64", return_background=True)

    # Bit-for-bit determinism across repeated OpenMP runs
    np.testing.assert_array_equal(F32_a, F32_b)
    np.testing.assert_array_equal(B32_a, B32_b)

    # Accuracy vs f64 stays < 1e-6 with FTZ/DAZ + SSE-RGB + OpenMP
    assert float(np.max(np.abs(F32_a.astype(np.float64) - F64))) < 1e-6
    assert float(np.max(np.abs(B32_a.astype(np.float64) - B64))) < 1e-6
