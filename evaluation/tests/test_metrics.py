import math

import numpy as np
import pytest

from fastmlfe2_eval.metrics import gradient_error, mse_error, sad_error
from fastmlfe2_eval.patterns import (
    make_centered_vertical_step_case,
    make_checkerboard_case,
    make_saturating_slab_case,
    make_shifted_vertical_step_pair_case,
)


def test_sad_zero_for_identical():
    case = make_saturating_slab_case(8, 8)
    assert sad_error(case.reference_fg, case.reference_fg, case.weights, case.mask) == 0.0


def test_mse_zero_for_identical():
    case = make_saturating_slab_case(8, 8)
    assert mse_error(case.reference_fg, case.reference_fg, case.weights, case.mask) == 0.0


def test_gradient_error_zero_for_identical():
    case = make_centered_vertical_step_case(32, 32)
    assert gradient_error(case.reference_fg, case.reference_fg, case.weights, case.mask) == 0.0


def test_saturating_slab_matches_sad_near_supremum_formula():
    epsilon = 1.0 / 255.0
    case = make_saturating_slab_case(8, 10, epsilon=epsilon)
    actual = sad_error(case.probe_fg, case.reference_fg, case.weights, case.mask)
    expected = 3.0 * 8 * 10 * (1.0 - epsilon)
    assert actual == pytest.approx(expected)


def test_saturating_slab_matches_mean_mse_formula():
    epsilon = 1.0 / 255.0
    case = make_saturating_slab_case(8, 10, epsilon=epsilon)
    actual = mse_error(case.probe_fg, case.reference_fg, case.weights, case.mask)
    assert actual == pytest.approx(1.0 - epsilon)


def test_gradient_error_positive_for_centered_vertical_step():
    case = make_centered_vertical_step_case(32, 32)
    assert gradient_error(case.probe_fg, case.reference_fg, case.weights, case.mask) > 1e-12


def test_gradient_error_positive_for_shifted_vertical_step_pair():
    case = make_shifted_vertical_step_pair_case(32, 32)
    assert gradient_error(case.probe_fg, case.reference_fg, case.weights, case.mask) > 1e-12


def test_gradient_error_positive_for_checkerboard():
    case = make_checkerboard_case(32, 32)
    assert gradient_error(case.probe_fg, case.reference_fg, case.weights, case.mask) > 1e-12


def test_empty_mask_returns_zero():
    case = make_centered_vertical_step_case(16, 16)
    empty_mask = np.zeros_like(case.mask, dtype=bool)
    assert sad_error(case.probe_fg, case.reference_fg, case.weights, empty_mask) == 0.0
    assert mse_error(case.probe_fg, case.reference_fg, case.weights, empty_mask) == 0.0
    assert gradient_error(case.probe_fg, case.reference_fg, case.weights, empty_mask) == 0.0


@pytest.mark.parametrize("bad_sigma", [0.0, -1.0, math.nan, math.inf])
def test_gradient_error_rejects_invalid_sigma(bad_sigma):
    case = make_centered_vertical_step_case(16, 16)
    with pytest.raises(ValueError, match="sigma must be a finite positive value"):
        gradient_error(case.probe_fg, case.reference_fg, case.weights, case.mask, sigma=bad_sigma)


def test_gradient_error_small_sigma_stays_finite():
    case = make_centered_vertical_step_case(16, 16)
    val = gradient_error(case.probe_fg, case.reference_fg, case.weights, case.mask, sigma=0.1)
    assert math.isfinite(val) and val >= 0.0


@pytest.mark.parametrize(("h", "w", "sigma"), [(8, 8, 50.0), (4, 4, 100.0), (8, 8, 100.0)])
def test_gradient_error_large_sigma_on_small_image_exact_and_finite(
    h: int, w: int, sigma: float
):
    case = make_centered_vertical_step_case(h, w)
    actual = gradient_error(case.probe_fg, case.reference_fg, case.weights, case.mask, sigma=sigma)
    assert math.isfinite(actual) and actual > 0.0

    # Exact 1D-separable reflection reference (zero scipy 2D overread corruption)
    r = max(1, int(3.0 * sigma))
    x = np.linspace(-r, r, 2 * r + 1, dtype=np.float64)
    u = x / sigma
    g = np.exp(-0.5 * np.square(u))
    dg = -u * g
    g /= float(np.linalg.norm(g))
    dg /= float(np.linalg.norm(dg))

    def _ref_correlate1d_reflect(arr_1d: np.ndarray, kernel: np.ndarray) -> np.ndarray:
        n = arr_1d.shape[0]
        k = kernel.shape[0]
        half = k // 2
        out = np.empty(n, dtype=np.float64)
        for i in range(n):
            acc = 0.0
            for j in range(k):
                idx = i + j - half
                # SciPy 'reflect' mode: mirror across boundary half-pixel (d c b a | a b c d)
                while idx < 0 or idx >= n:
                    idx = -idx - 1 if idx < 0 else 2 * n - 1 - idx
                acc += arr_1d[idx] * kernel[j]
            out[i] = acc
        return out

    ref_ch = case.reference_fg[:, :, 0].astype(np.float64)
    dx_rows = np.vstack([_ref_correlate1d_reflect(ref_ch[row], dg) for row in range(h)])
    dx = np.column_stack([_ref_correlate1d_reflect(dx_rows[:, col], g) for col in range(w)])
    dy_cols = np.column_stack([_ref_correlate1d_reflect(ref_ch[:, col], dg) for col in range(w)])
    dy = np.vstack([_ref_correlate1d_reflect(dy_cols[row], g) for row in range(h)])
    expected = 3.0 * float(np.sum(np.hypot(dx, dy) ** 2))
    assert actual == pytest.approx(expected, rel=1e-12, abs=1e-12)


def test_gradient_error_tiny_sigma_finite_no_warnings():
    import warnings

    case = make_centered_vertical_step_case(8, 8)
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        val = gradient_error(
            case.probe_fg, case.reference_fg, case.weights, case.mask, sigma=1e-200
        )
    assert math.isfinite(val) and val >= 0.0
    assert caught == []
