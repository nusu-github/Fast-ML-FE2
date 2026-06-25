from __future__ import annotations

import numpy as np
import pytest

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


def test_symmetric_edge_weights_reconstruct_baseline_internal_edges():
    rng = np.random.default_rng(31415)
    alpha = rng.random((6, 8), dtype=np.float32)
    neighbor_weights, *_ = _baseline_coefficients(alpha, 5e-3, 0.1)
    horizontal = np.empty((6, 7, 2), dtype=np.float32)
    vertical = np.empty((5, 8, 2), dtype=np.float32)

    cpu_backend._build_symmetric_edge_weights(
        alpha, np.float32(5e-3), np.float32(0.1), horizontal, vertical
    )

    for y in range(alpha.shape[0]):
        for x in range(alpha.shape[1] - 1):
            expected = neighbor_weights[y, x, 1]
            np.testing.assert_allclose(horizontal[y, x, :], expected, rtol=1e-6, atol=1e-7)
            np.testing.assert_allclose(
                expected, neighbor_weights[y, x + 1, 0], rtol=1e-6, atol=1e-7
            )
    for y in range(alpha.shape[0] - 1):
        for x in range(alpha.shape[1]):
            expected = neighbor_weights[y, x, 3]
            np.testing.assert_allclose(vertical[y, x, :], expected, rtol=1e-6, atol=1e-7)
            np.testing.assert_allclose(
                expected, neighbor_weights[y + 1, x, 2], rtol=1e-6, atol=1e-7
            )


def test_symmetric_edge_weights_accept_degenerate_edge_buffers():
    alpha = np.array([[0.25, 0.75]], dtype=np.float32)
    horizontal = np.empty((1, 1, 2), dtype=np.float32)
    vertical = np.empty((0, 2, 2), dtype=np.float32)

    cpu_backend._build_symmetric_edge_weights(
        alpha, np.float32(5e-3), np.float32(0.1), horizontal, vertical
    )

    np.testing.assert_allclose(horizontal[0, 0, :], 0.055, rtol=1e-6, atol=1e-7)
    assert vertical.shape == (0, 2, 2)


def test_fused_resize_red_black_level_matches_resize_then_two_half_steps():
    rng = np.random.default_rng(27182)
    h_prev, w_prev = 5, 4
    h, w = 8, 7
    previous_foreground = rng.random((h_prev, w_prev, 3), dtype=np.float32)
    previous_background = rng.random((h_prev, w_prev, 3), dtype=np.float32)
    image = rng.random((h, w, 3), dtype=np.float32)
    alpha = rng.random((h, w), dtype=np.float32)

    resized_foreground = np.empty((h, w, 3), dtype=np.float32)
    resized_background = np.empty((h, w, 3), dtype=np.float32)
    cpu_backend._resize_nearest_rgb(resized_foreground, previous_foreground)
    cpu_backend._resize_nearest_rgb(resized_background, previous_background)

    coeffs = _baseline_coefficients(alpha, 5e-3, 0.1)
    cpu_backend._update_red_black_half_step(
        resized_foreground, resized_background, image, alpha, *coeffs, h, w, 0
    )
    cpu_backend._update_red_black_half_step(
        resized_foreground, resized_background, image, alpha, *coeffs, h, w, 1
    )

    fused_foreground = np.empty((h, w, 3), dtype=np.float32)
    fused_background = np.empty((h, w, 3), dtype=np.float32)
    cpu_backend._fused_resize_red_black_level(
        fused_foreground,
        fused_background,
        image,
        alpha,
        previous_foreground,
        previous_background,
        np.float32(5e-3),
        np.float32(0.1),
    )

    np.testing.assert_allclose(fused_foreground, resized_foreground, rtol=2e-6, atol=2e-6)
    np.testing.assert_allclose(fused_background, resized_background, rtol=2e-6, atol=2e-6)


def test_fused_resize_red_black_level_rejects_mismatched_current_shapes():
    previous_foreground = np.zeros((2, 2, 3), dtype=np.float32)
    previous_background = np.zeros((2, 2, 3), dtype=np.float32)
    foreground = np.empty((3, 4, 3), dtype=np.float32)
    background = np.empty((4, 4, 3), dtype=np.float32)
    image = np.zeros((4, 4, 3), dtype=np.float32)
    alpha = np.zeros((4, 4), dtype=np.float32)

    with pytest.raises(RuntimeError, match="current-level shapes"):
        cpu_backend._fused_resize_red_black_level(
            foreground,
            background,
            image,
            alpha,
            previous_foreground,
            previous_background,
            np.float32(5e-3),
            np.float32(0.1),
        )


def test_fused_resize_red_black_level_rejects_mismatched_previous_shapes():
    previous_foreground = np.zeros((2, 2, 3), dtype=np.float32)
    previous_background = np.zeros((2, 3, 3), dtype=np.float32)
    foreground = np.empty((4, 4, 3), dtype=np.float32)
    background = np.empty((4, 4, 3), dtype=np.float32)
    image = np.zeros((4, 4, 3), dtype=np.float32)
    alpha = np.zeros((4, 4), dtype=np.float32)

    with pytest.raises(RuntimeError, match="previous-level shapes"):
        cpu_backend._fused_resize_red_black_level(
            foreground,
            background,
            image,
            alpha,
            previous_foreground,
            previous_background,
            np.float32(5e-3),
            np.float32(0.1),
        )
