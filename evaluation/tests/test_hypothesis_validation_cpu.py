from __future__ import annotations

import numpy as np

from fastmlfe2_eval.estimator import _cpu as cpu_backend


def _baseline_coefficients(alpha: np.ndarray, eps: float, omega: float):
    h, w = alpha.shape
    neighbor_weights = np.empty((h, w, 4), dtype=np.float32)
    inverse_weight_sum = np.empty((h, w), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((h, w), dtype=np.float32)
    foreground_gain = np.empty((h, w), dtype=np.float32)
    background_gain = np.empty((h, w), dtype=np.float32)
    cpu_backend._build_level_solver_coefficients(
        alpha,
        np.float32(eps),
        np.float32(omega),
        neighbor_weights,
        inverse_weight_sum,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )
    return (
        neighbor_weights,
        inverse_weight_sum,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )


def _normalized_coefficients(alpha: np.ndarray, eps: float, omega: float):
    h, w = alpha.shape
    lambda_weights = np.empty((h, w, 4), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((h, w), dtype=np.float32)
    foreground_gain = np.empty((h, w), dtype=np.float32)
    background_gain = np.empty((h, w), dtype=np.float32)
    cpu_backend._build_level_solver_coefficients_normalized(
        alpha,
        np.float32(eps),
        np.float32(omega),
        lambda_weights,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )
    return lambda_weights, inverse_weight_sum_plus_one, foreground_gain, background_gain


def test_hypothesis_private_helpers_are_exported():
    assert hasattr(cpu_backend, "_build_level_solver_coefficients_normalized")
    assert hasattr(cpu_backend, "_update_red_black_half_step_normalized")
    assert hasattr(cpu_backend, "_build_symmetric_edge_weights")
    assert hasattr(cpu_backend, "_update_red_black_half_step_symmetric_edges")
    assert hasattr(cpu_backend, "_fused_resize_red_black_level")


def test_experimental_helpers_accept_float32_arrays():
    alpha = np.full((3, 3), 0.5, dtype=np.float32)
    lambda_weights = np.empty((3, 3, 4), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((3, 3), dtype=np.float32)
    foreground_gain = np.empty((3, 3), dtype=np.float32)
    background_gain = np.empty((3, 3), dtype=np.float32)

    cpu_backend._build_level_solver_coefficients_normalized(
        alpha,
        np.float32(0.1),
        np.float32(0.0),
        lambda_weights,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )

    np.testing.assert_allclose(lambda_weights.sum(axis=2), 1.0, atol=1e-6)


def test_normalized_coefficients_match_baseline_ratios():
    rng = np.random.default_rng(20260625)
    alpha = rng.random((7, 9), dtype=np.float32)
    neighbor_weights, inv_w, inv_wp1, fg_gain, bg_gain = _baseline_coefficients(
        alpha, 5e-3, 0.1
    )
    lambda_weights, norm_inv_wp1, norm_fg_gain, norm_bg_gain = _normalized_coefficients(
        alpha, 5e-3, 0.1
    )

    np.testing.assert_allclose(
        lambda_weights,
        neighbor_weights * inv_w[:, :, None],
        rtol=1e-6,
        atol=1e-7,
    )
    np.testing.assert_allclose(lambda_weights.sum(axis=2), 1.0, rtol=1e-6, atol=1e-6)
    np.testing.assert_allclose(norm_inv_wp1, inv_wp1, rtol=1e-6, atol=1e-7)
    np.testing.assert_allclose(norm_fg_gain, fg_gain, rtol=1e-6, atol=1e-7)
    np.testing.assert_allclose(norm_bg_gain, bg_gain, rtol=1e-6, atol=1e-7)


def test_normalized_red_black_half_step_matches_baseline():
    rng = np.random.default_rng(11235)
    h, w = 8, 7
    foreground = rng.random((h, w, 3), dtype=np.float32)
    background = rng.random((h, w, 3), dtype=np.float32)
    image = rng.random((h, w, 3), dtype=np.float32)
    alpha = rng.random((h, w), dtype=np.float32)

    base_foreground = foreground.copy()
    base_background = background.copy()
    norm_foreground = foreground.copy()
    norm_background = background.copy()

    neighbor_weights, inv_w, inv_wp1, fg_gain, bg_gain = _baseline_coefficients(
        alpha, 5e-3, 0.1
    )
    lambda_weights, norm_inv_wp1, norm_fg_gain, norm_bg_gain = _normalized_coefficients(
        alpha, 5e-3, 0.1
    )

    cpu_backend._update_red_black_half_step(
        base_foreground,
        base_background,
        image,
        alpha,
        neighbor_weights,
        inv_w,
        inv_wp1,
        fg_gain,
        bg_gain,
        h,
        w,
        0,
    )
    cpu_backend._update_red_black_half_step_normalized(
        norm_foreground,
        norm_background,
        image,
        alpha,
        lambda_weights,
        norm_inv_wp1,
        norm_fg_gain,
        norm_bg_gain,
        h,
        w,
        0,
    )

    np.testing.assert_allclose(norm_foreground, base_foreground, rtol=2e-6, atol=2e-6)
    np.testing.assert_allclose(norm_background, base_background, rtol=2e-6, atol=2e-6)
