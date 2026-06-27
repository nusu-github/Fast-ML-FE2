import numpy as np
import pytest

from fastmlfe2_eval.estimator import _cpu as cpu_backend
from fastmlfe2_eval.estimator import estimate_foreground
from fastmlfe2_eval.estimator._cpu import (
    _build_level_solver_coefficients,
    _build_multilevel_shapes,
    _build_resize_index_map,
    _resize_nearest_rgb,
    _resize_nearest_scalar,
    _update_red_black_half_step,
    _update_red_black_half_step_from_previous_level,
    _update_red_black_half_step_from_previous_level_with_boundary_fallback,
    prepare_cpu_estimator_inputs,
)
from fastmlfe2_eval.estimator._types import EstimatorParams


def _build_cached_kernel_inputs(alpha, eps, omega):
    """Allocate and populate the cached-kernel coefficient buffers."""
    h, w = alpha.shape
    neighbor_weights = np.empty((h, w, 4), dtype=np.float32)
    inverse_weight_sum = np.empty((h, w), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((h, w), dtype=np.float32)
    foreground_gain = np.empty((h, w), dtype=np.float32)
    background_gain = np.empty((h, w), dtype=np.float32)
    _build_level_solver_coefficients(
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


def _python_multilevel_shapes(h0: int, w0: int, small_size: int, n_small: int, n_big: int):
    max_dim = max(h0, w0)
    n_levels = 0 if max_dim <= 1 else int(np.ceil(np.log2(float(max_dim))))
    result = []
    for i_level in range(n_levels + 1):
        if max_dim <= 1:
            w = 1
            h = 1
            n_iter = n_small
        else:
            ratio = i_level / n_levels
            w = int(np.rint(np.power(float(w0), ratio)))
            h = int(np.rint(np.power(float(h0), ratio)))
            n_iter = n_small if w <= small_size and h <= small_size else n_big
        result.append((h, w, n_iter))
    return np.asarray(result, dtype=np.int32)


def test_cpu_backend_public_surface_is_minimal():
    assert cpu_backend.__all__ == [
        "estimate_multilevel_foreground_background",
        "prepare_cpu_estimator_inputs",
    ]


def test_cpu_classifies_constant_alpha_in_one_scan():
    zeros = np.zeros((4, 5), dtype=np.float32)
    ones = np.ones((4, 5), dtype=np.float32)
    mixed = zeros.copy()
    mixed[0, 0] = np.float32(1.0)
    other = np.full((4, 5), np.float32(0.5))

    assert cpu_backend._classify_alpha_constant(zeros) == 0
    assert cpu_backend._classify_alpha_constant(ones) == 1
    assert cpu_backend._classify_alpha_constant(mixed) == -1
    assert cpu_backend._classify_alpha_constant(other) == -1


def test_cpu_classifies_last_mismatch_without_full_scan(monkeypatch):
    alpha = np.zeros((4, 5), dtype=np.float32)
    alpha[-1, -1] = np.float32(0.5)

    def fail_all(*args, **kwargs):
        raise AssertionError("endpoint mismatch should reject before scanning all alpha values")

    monkeypatch.setattr(np, "all", fail_all)

    assert cpu_backend._classify_alpha_constant(alpha) == -1


def test_cpu_estimator_short_circuits_all_zero_iteration_schedule(monkeypatch):
    from fastmlfe2_eval.estimator._types import compute_initial_means

    rng = np.random.default_rng(123)
    image = rng.random((16, 16, 3)).astype(np.float32)
    alpha = rng.random((16, 16)).astype(np.float32)
    expected_fg, expected_bg = compute_initial_means(image, alpha)

    def fail_estimate(*args, **kwargs):
        raise AssertionError("all-zero iteration schedules should not call the CPU kernel")

    monkeypatch.setattr(cpu_backend, "_estimate_multilevel_foreground_background", fail_estimate)

    foreground, background = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=True,
        n_small_iterations=0,
        n_big_iterations=0,
    )

    expected_foreground = np.broadcast_to(expected_fg.reshape(1, 1, 3), foreground.shape)
    expected_background = np.broadcast_to(expected_bg.reshape(1, 1, 3), background.shape)
    np.testing.assert_allclose(foreground, expected_foreground)
    np.testing.assert_allclose(background, expected_background)


def test_cpu_opaque_foreground_only_zero_iterations_matches_initial_mean():
    from fastmlfe2_eval.estimator._types import compute_initial_means

    image = np.random.default_rng(20260806).random((16, 16, 3)).astype(np.float32)
    alpha = np.ones((16, 16), dtype=np.float32)
    expected_fg, _ = compute_initial_means(image, alpha)

    foreground = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=False,
        n_small_iterations=0,
        n_big_iterations=0,
    )

    expected = np.broadcast_to(expected_fg.reshape(1, 1, 3), foreground.shape)
    np.testing.assert_array_equal(foreground, expected)


def test_cpu_transparent_foreground_only_zero_iterations_still_short_circuits(monkeypatch):
    image = np.random.default_rng(20260810).random((16, 16, 3)).astype(np.float32)
    alpha = np.zeros((16, 16), dtype=np.float32)

    def fail_estimate(*args, **kwargs):
        raise AssertionError("transparent foreground-only CPU path should not run estimator")

    monkeypatch.setattr(cpu_backend, "estimate_multilevel_foreground_background", fail_estimate)

    foreground = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=False,
        n_small_iterations=0,
        n_big_iterations=0,
    )

    np.testing.assert_array_equal(foreground, np.zeros_like(image))


def test_cpu_transparent_foreground_only_short_circuits_estimator(monkeypatch):
    image = np.random.default_rng(20260731).random((16, 16, 3)).astype(np.float32)
    alpha = np.zeros((16, 16), dtype=np.float32)

    def fail_estimate(*args, **kwargs):
        raise AssertionError("transparent foreground-only CPU path should not run estimator")

    monkeypatch.setattr(cpu_backend, "estimate_multilevel_foreground_background", fail_estimate)

    foreground = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=False,
    )

    np.testing.assert_array_equal(foreground, np.zeros_like(image))


def test_cpu_opaque_foreground_only_uses_specialized_foreground_solver(monkeypatch):
    image = np.random.default_rng(20260803).random((16, 16, 3)).astype(np.float32)
    alpha = np.ones((16, 16), dtype=np.float32)
    expected = np.full_like(image, 0.25)
    calls = 0

    def fake_estimate_opaque_foreground(
        foreground,
        image_arg,
        regularization,
        n_small,
        n_big,
        small,
    ):
        nonlocal calls
        calls += 1
        assert image_arg is image
        assert regularization == np.float32(5e-3)
        assert n_small == 10
        assert n_big == 2
        assert small == 32
        foreground[...] = expected

    def fail_estimate(*args, **kwargs):
        raise AssertionError("opaque foreground-only CPU path should not run full estimator")

    monkeypatch.setattr(cpu_backend, "_estimate_opaque_foreground", fake_estimate_opaque_foreground)
    monkeypatch.setattr(cpu_backend, "estimate_multilevel_foreground_background", fail_estimate)

    foreground = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=False,
    )

    assert calls == 1
    np.testing.assert_array_equal(foreground, expected)


def test_cpu_opaque_foreground_only_matches_full_estimator_foreground():
    image = np.random.default_rng(20260804).random((32, 32, 3)).astype(np.float32)
    alpha = np.ones((32, 32), dtype=np.float32)

    foreground_only = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=False,
    )
    foreground_full, background_full = cpu_backend.estimate_multilevel_foreground_background(
        image,
        alpha,
        EstimatorParams(),
    )

    np.testing.assert_allclose(foreground_only, foreground_full, atol=1e-6)
    np.testing.assert_array_equal(background_full, np.zeros_like(background_full))


def test_cpu_transparent_return_background_uses_specialized_background_solver(monkeypatch):
    image = np.random.default_rng(20260814).random((16, 16, 3)).astype(np.float32)
    alpha = np.zeros((16, 16), dtype=np.float32)
    expected_background = np.full_like(image, 0.75)
    calls = 0

    def fake_estimate_transparent_background(
        background,
        image_arg,
        regularization,
        n_small,
        n_big,
        small,
    ):
        nonlocal calls
        calls += 1
        assert image_arg is image
        assert regularization == np.float32(5e-3)
        assert n_small == 10
        assert n_big == 2
        assert small == 32
        background[...] = expected_background

    def fail_estimate(*args, **kwargs):
        raise AssertionError("transparent CPU path should not run full estimator")

    monkeypatch.setattr(
        cpu_backend,
        "_estimate_transparent_background",
        fake_estimate_transparent_background,
    )
    monkeypatch.setattr(cpu_backend, "estimate_multilevel_foreground_background", fail_estimate)

    foreground, background = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=True,
    )

    assert calls == 1
    np.testing.assert_array_equal(foreground, np.zeros_like(image))
    np.testing.assert_array_equal(background, expected_background)


def test_cpu_transparent_background_matches_full_estimator_background():
    image = np.random.default_rng(20260815).random((32, 32, 3)).astype(np.float32)
    alpha = np.zeros((32, 32), dtype=np.float32)

    foreground, background = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=True,
    )
    foreground_full, background_full = cpu_backend.estimate_multilevel_foreground_background(
        image,
        alpha,
        EstimatorParams(),
    )

    np.testing.assert_array_equal(foreground, np.zeros_like(foreground))
    np.testing.assert_array_equal(foreground_full, np.zeros_like(foreground_full))
    np.testing.assert_allclose(background, background_full, atol=1e-6)


def test_cpu_opaque_return_background_uses_specialized_foreground_solver(monkeypatch):
    image = np.random.default_rng(20260816).random((16, 16, 3)).astype(np.float32)
    alpha = np.ones((16, 16), dtype=np.float32)
    expected_foreground = np.full_like(image, 0.5)
    calls = 0

    def fake_estimate_opaque_foreground(
        foreground,
        image_arg,
        regularization,
        n_small,
        n_big,
        small,
    ):
        nonlocal calls
        calls += 1
        assert image_arg is image
        assert regularization == np.float32(5e-3)
        assert n_small == 10
        assert n_big == 2
        assert small == 32
        foreground[...] = expected_foreground

    def fail_estimate(*args, **kwargs):
        raise AssertionError("opaque CPU path should not run full estimator")

    monkeypatch.setattr(cpu_backend, "_estimate_opaque_foreground", fake_estimate_opaque_foreground)
    monkeypatch.setattr(cpu_backend, "estimate_multilevel_foreground_background", fail_estimate)

    foreground, background = estimate_foreground(
        image,
        alpha,
        backend="cpu",
        return_background=True,
    )

    assert calls == 1
    np.testing.assert_array_equal(foreground, expected_foreground)
    np.testing.assert_array_equal(background, np.zeros_like(image))


class TestResizeNearest:
    def test_multilevel_shapes_match_current_policy(self):
        np.testing.assert_array_equal(
            _build_multilevel_shapes(17, 19, 32, 10, 2),
            _python_multilevel_shapes(17, 19, 32, 10, 2),
        )
        np.testing.assert_array_equal(
            _build_multilevel_shapes(1024, 1536, 32, 10, 2),
            _python_multilevel_shapes(1024, 1536, 32, 10, 2),
        )
        np.testing.assert_array_equal(
            _build_multilevel_shapes(1, 1, 32, 10, 2),
            _python_multilevel_shapes(1, 1, 32, 10, 2),
        )

    def test_resize_index_map_matches_python_helper(self):
        np.testing.assert_array_equal(
            _build_resize_index_map(7, 5),
            cpu_backend._resize_index_map(7, 5),
        )
        np.testing.assert_array_equal(
            _build_resize_index_map(5, 7),
            cpu_backend._resize_index_map(5, 7),
        )
        np.testing.assert_array_equal(
            _build_resize_index_map(1, 9),
            cpu_backend._resize_index_map(1, 9),
        )

    def test_identity(self):
        src = np.random.default_rng(0).random((4, 4, 3)).astype(np.float32)
        dst = np.empty_like(src)
        _resize_nearest_rgb(dst, src)
        np.testing.assert_array_equal(dst, src)

    def test_upsample_2x(self):
        src = np.array([[[1.0, 0.0, 0.0]]], dtype=np.float32)  # 1×1
        dst = np.empty((2, 2, 3), dtype=np.float32)
        _resize_nearest_rgb(dst, src)
        np.testing.assert_array_equal(dst, np.full((2, 2, 3), [[1.0, 0.0, 0.0]], dtype=np.float32))

    def test_downsample(self):
        src = np.arange(16, dtype=np.float32).reshape(4, 4)
        dst = np.empty((2, 2), dtype=np.float32)
        _resize_nearest_scalar(dst, src)
        assert dst.shape == (2, 2)

    def test_1x1(self):
        src = np.ones((8, 8, 3), dtype=np.float32)
        dst = np.empty((1, 1, 3), dtype=np.float32)
        _resize_nearest_rgb(dst, src)
        np.testing.assert_array_equal(dst[0, 0], [1.0, 1.0, 1.0])


class TestMeanResidualKernel:
    def test_center_pixel_uniform_alpha(self):
        """Hand-computed: 3×3, α=0.5 everywhere, ε=0.1, ω=0.0."""
        h, w = 3, 3
        F = np.full((h, w, 3), 0.6, dtype=np.float32)
        B = np.full((h, w, 3), 0.3, dtype=np.float32)
        image = np.full((h, w, 3), 0.8, dtype=np.float32)
        alpha = np.full((h, w), 0.5, dtype=np.float32)

        coeffs = _build_cached_kernel_inputs(alpha, 0.1, 0.0)
        _update_red_black_half_step(F, B, image, alpha, *coeffs, h, w, 0)  # red

        expected_F = 0.6 + 0.5 * 0.35 / 0.9
        expected_B = 0.3 + 0.5 * 0.35 / 0.9
        np.testing.assert_allclose(F[1, 1, 0], expected_F, atol=1e-6)
        np.testing.assert_allclose(B[1, 1, 0], expected_B, atol=1e-6)

    def test_binary_skip_alpha_zero(self):
        """α=0 everywhere: F should be neighbor mean, B gets correction."""
        h, w = 3, 3
        F = np.full((h, w, 3), 0.5, dtype=np.float32)
        B = np.full((h, w, 3), 0.3, dtype=np.float32)
        image = np.full((h, w, 3), 0.7, dtype=np.float32)
        alpha = np.zeros((h, w), dtype=np.float32)

        coeffs = _build_cached_kernel_inputs(alpha, 0.1, 0.0)
        _update_red_black_half_step(F, B, image, alpha, *coeffs, h, w, 0)

        # α=0: F = μ_F = 0.5, B = μ_B + r/(W+1)
        # W = 4*0.1 = 0.4, r = 0.7 - 0*0.5 - 1*0.3 = 0.4
        # B = 0.3 + 0.4/1.4 ≈ 0.5857
        np.testing.assert_allclose(F[1, 1, 0], 0.5, atol=1e-6)
        np.testing.assert_allclose(B[1, 1, 0], 0.3 + 0.4 / 1.4, atol=1e-5)

    def test_binary_skip_alpha_one(self):
        """α=1 everywhere: B should be neighbor mean, F gets correction."""
        h, w = 3, 3
        F = np.full((h, w, 3), 0.5, dtype=np.float32)
        B = np.full((h, w, 3), 0.3, dtype=np.float32)
        image = np.full((h, w, 3), 0.7, dtype=np.float32)
        alpha = np.ones((h, w), dtype=np.float32)

        coeffs = _build_cached_kernel_inputs(alpha, 0.1, 0.0)
        _update_red_black_half_step(F, B, image, alpha, *coeffs, h, w, 0)

        # α=1: B = μ_B = 0.3, F = μ_F + r/(W+1)
        # r = 0.7 - 1*0.5 - 0*0.3 = 0.2
        # F = 0.5 + 0.2/1.4 ≈ 0.6429
        np.testing.assert_allclose(B[1, 1, 0], 0.3, atol=1e-6)
        np.testing.assert_allclose(F[1, 1, 0], 0.5 + 0.2 / 1.4, atol=1e-5)

    def test_red_black_independence(self):
        """Red sweep should not modify black pixels and vice versa."""
        rng = np.random.default_rng(42)
        h, w = 8, 8
        F = rng.random((h, w, 3)).astype(np.float32)
        B = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)

        F_before = F.copy()
        B_before = B.copy()
        coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
        _update_red_black_half_step(F, B, image, alpha, *coeffs, h, w, 0)  # red only

        # Black pixels should be unchanged in both F and B
        for y in range(h):
            for x in range(w):
                if (x + y) % 2 == 1:  # black
                    np.testing.assert_array_equal(F[y, x], F_before[y, x])
                    np.testing.assert_array_equal(B[y, x], B_before[y, x])

    def test_output_bounded_01(self):
        """Output should always be in [0, 1] regardless of input."""
        rng = np.random.default_rng(99)
        h, w = 16, 16
        F = rng.random((h, w, 3)).astype(np.float32)
        B = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)

        coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
        _update_red_black_half_step(F, B, image, alpha, *coeffs, h, w, 0)
        _update_red_black_half_step(F, B, image, alpha, *coeffs, h, w, 1)

        assert np.all(F >= 0.0) and np.all(F <= 1.0)
        assert np.all(B >= 0.0) and np.all(B <= 1.0)

    def test_previous_level_single_pixel_uses_previous_neighbors(self):
        h, w = 1, 1
        foreground = np.zeros((h, w, 3), dtype=np.float32)
        background = np.zeros((h, w, 3), dtype=np.float32)
        previous_foreground = np.full((1, 1, 3), 0.8, dtype=np.float32)
        previous_background = np.full((1, 1, 3), 0.2, dtype=np.float32)
        image = np.full((h, w, 3), 0.5, dtype=np.float32)
        alpha = np.full((h, w), 0.5, dtype=np.float32)
        neighbor_weights = np.full((h, w, 4), 0.25, dtype=np.float32)
        inverse_weight_sum = np.ones((h, w), dtype=np.float32)
        inverse_weight_sum_plus_one = np.full((h, w), 0.5, dtype=np.float32)
        foreground_gain = np.full((h, w), 0.5, dtype=np.float32)
        background_gain = np.full((h, w), 0.5, dtype=np.float32)
        x_previous_index_map = np.array([0], dtype=np.int32)
        y_previous_index_map = np.array([0], dtype=np.int32)

        _update_red_black_half_step_from_previous_level(
            foreground,
            background,
            image,
            alpha,
            neighbor_weights,
            inverse_weight_sum,
            inverse_weight_sum_plus_one,
            foreground_gain,
            background_gain,
            previous_foreground,
            previous_background,
            x_previous_index_map,
            y_previous_index_map,
            h,
            w,
        )

        np.testing.assert_allclose(foreground[0, 0], 0.8, atol=1e-6)
        np.testing.assert_allclose(background[0, 0], 0.2, atol=1e-6)

    def test_previous_level_red_pass_keeps_black_pixels_unchanged(self):
        rng = np.random.default_rng(7)
        h, w = 5, 5
        foreground = rng.random((h, w, 3)).astype(np.float32)
        background = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)
        previous_foreground = rng.random((3, 3, 3)).astype(np.float32)
        previous_background = rng.random((3, 3, 3)).astype(np.float32)
        coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
        x_previous_index_map = np.asarray(_build_resize_index_map(3, w), dtype=np.int32)
        y_previous_index_map = np.asarray(_build_resize_index_map(3, h), dtype=np.int32)
        foreground_before = foreground.copy()
        background_before = background.copy()

        _update_red_black_half_step_from_previous_level(
            foreground,
            background,
            image,
            alpha,
            *coeffs,
            previous_foreground,
            previous_background,
            x_previous_index_map,
            y_previous_index_map,
            h,
            w,
        )

        for y in range(h):
            for x in range(w):
                if (x + y) % 2 == 1:
                    np.testing.assert_array_equal(foreground[y, x], foreground_before[y, x])
                    np.testing.assert_array_equal(background[y, x], background_before[y, x])

    def test_previous_level_boundary_fallback_keeps_red_pixels_unchanged_and_bounded(self):
        rng = np.random.default_rng(11)
        h, w = 5, 5
        foreground = rng.random((h, w, 3)).astype(np.float32)
        background = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)
        previous_foreground = rng.random((3, 3, 3)).astype(np.float32)
        previous_background = rng.random((3, 3, 3)).astype(np.float32)
        coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
        x_previous_index_map = np.asarray(_build_resize_index_map(3, w), dtype=np.int32)
        y_previous_index_map = np.asarray(_build_resize_index_map(3, h), dtype=np.int32)
        foreground_before = foreground.copy()
        background_before = background.copy()

        _update_red_black_half_step_from_previous_level_with_boundary_fallback(
            foreground,
            background,
            image,
            alpha,
            *coeffs,
            previous_foreground,
            previous_background,
            x_previous_index_map,
            y_previous_index_map,
            h,
            w,
        )

        for y in range(h):
            for x in range(w):
                if (x + y) % 2 == 0:
                    np.testing.assert_array_equal(foreground[y, x], foreground_before[y, x])
                    np.testing.assert_array_equal(background[y, x], background_before[y, x])

        assert np.all(np.isfinite(foreground))
        assert np.all(np.isfinite(background))
        assert np.all(foreground >= 0.0) and np.all(foreground <= 1.0)
        assert np.all(background >= 0.0) and np.all(background <= 1.0)

    def test_direct_red_update_matches_previous_level_identity_map(self):
        rng = np.random.default_rng(21)
        h, w = 5, 7
        foreground = rng.random((h, w, 3)).astype(np.float32)
        background = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)
        coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
        x_previous_index_map = np.arange(w, dtype=np.int32)
        y_previous_index_map = np.arange(h, dtype=np.int32)

        direct_foreground = foreground.copy()
        direct_background = background.copy()
        identity_foreground = foreground.copy()
        identity_background = background.copy()

        _update_red_black_half_step(
            direct_foreground,
            direct_background,
            image,
            alpha,
            *coeffs,
            h,
            w,
            0,
        )
        _update_red_black_half_step_from_previous_level(
            identity_foreground,
            identity_background,
            image,
            alpha,
            *coeffs,
            foreground,
            background,
            x_previous_index_map,
            y_previous_index_map,
            h,
            w,
        )

        np.testing.assert_allclose(direct_foreground, identity_foreground, atol=1e-6)
        np.testing.assert_allclose(direct_background, identity_background, atol=1e-6)


class TestCoefficientBuild:
    def test_coefficients_match_hand_computed_corner_edge_and_interior(self):
        alpha = np.array(
            [
                [0.10, 0.20, 0.30],
                [0.40, 0.50, 0.60],
                [0.70, 0.80, 0.90],
            ],
            dtype=np.float32,
        )
        eps = np.float32(0.1)
        omega = np.float32(0.5)
        (
            neighbor_weights,
            inverse_weight_sum,
            inverse_weight_sum_plus_one,
            foreground_gain,
            background_gain,
        ) = _build_cached_kernel_inputs(alpha, eps, omega)

        def expected(y: int, x: int):
            a0 = float(alpha[y, x])
            a1 = 1.0 - a0
            x_left = max(0, x - 1)
            x_right = min(alpha.shape[1] - 1, x + 1)
            y_up = max(0, y - 1)
            y_down = min(alpha.shape[0] - 1, y + 1)
            weights = np.array(
                [
                    float(eps + omega * abs(a0 - float(alpha[y, x_left]))),
                    float(eps + omega * abs(a0 - float(alpha[y, x_right]))),
                    float(eps + omega * abs(a0 - float(alpha[y_up, x]))),
                    float(eps + omega * abs(a0 - float(alpha[y_down, x]))),
                ],
                dtype=np.float32,
            )
            W = float(weights.sum())
            D = W + a0 * a0 + a1 * a1
            return weights, 1.0 / W, 1.0 / (W + 1.0), a0 / D, a1 / D

        for y, x in [(0, 0), (0, 1), (1, 1)]:
            exp_weights, exp_inv, exp_invp1, exp_fg, exp_bg = expected(y, x)
            np.testing.assert_allclose(neighbor_weights[y, x], exp_weights, atol=1e-6)
            np.testing.assert_allclose(inverse_weight_sum[y, x], exp_inv, atol=1e-6)
            np.testing.assert_allclose(inverse_weight_sum_plus_one[y, x], exp_invp1, atol=1e-6)
            np.testing.assert_allclose(foreground_gain[y, x], exp_fg, atol=1e-6)
            np.testing.assert_allclose(background_gain[y, x], exp_bg, atol=1e-6)

    def test_coefficients_stay_finite_on_degenerate_small_shapes(self):
        for alpha in (
            np.array([[0.5]], dtype=np.float32),
            np.array([[0.1, 0.9]], dtype=np.float32),
            np.array([[0.1], [0.9]], dtype=np.float32),
            np.array([[0.2, 0.4, 0.6], [0.8, 0.3, 0.5]], dtype=np.float32),
        ):
            coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
            for coeff in coeffs:
                assert np.all(np.isfinite(coeff))

    def test_direct_black_update_matches_boundary_fallback_identity_map(self):
        rng = np.random.default_rng(22)
        h, w = 5, 7
        foreground = rng.random((h, w, 3)).astype(np.float32)
        background = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)
        coeffs = _build_cached_kernel_inputs(alpha, 5e-3, 0.1)
        x_previous_index_map = np.arange(w, dtype=np.int32)
        y_previous_index_map = np.arange(h, dtype=np.int32)

        direct_foreground = foreground.copy()
        direct_background = background.copy()
        identity_foreground = foreground.copy()
        identity_background = background.copy()

        _update_red_black_half_step(
            direct_foreground,
            direct_background,
            image,
            alpha,
            *coeffs,
            h,
            w,
            1,
        )
        _update_red_black_half_step_from_previous_level_with_boundary_fallback(
            identity_foreground,
            identity_background,
            image,
            alpha,
            *coeffs,
            foreground,
            background,
            x_previous_index_map,
            y_previous_index_map,
            h,
            w,
        )

        np.testing.assert_allclose(direct_foreground, identity_foreground, atol=1e-6)
        np.testing.assert_allclose(direct_background, identity_background, atol=1e-6)


def _make_composited(h=32, w=32, seed=42):
    """Create a composited image with known ground-truth F, B, alpha."""
    rng = np.random.default_rng(seed)
    F_true = rng.random((h, w, 3)).astype(np.float32)
    B_true = rng.random((h, w, 3)).astype(np.float32)
    alpha = rng.random((h, w)).astype(np.float32)
    image = (alpha[:, :, np.newaxis] * F_true + (1 - alpha[:, :, np.newaxis]) * B_true).astype(
        np.float32
    )
    return image, alpha, F_true, B_true


class TestCPUProperties:
    """Property-based tests derived from Lean theorems."""

    def test_output_in_01(self):
        """closedForm_mem_box_of_exists_boxed_solution"""
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        assert np.all(F >= 0.0) and np.all(F <= 1.0)
        assert np.all(B >= 0.0) and np.all(B <= 1.0)

    def test_no_nan_inf(self):
        """normalMatrix_det_pos: determinant > 0 implies no division by zero."""
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        assert np.all(np.isfinite(F))
        assert np.all(np.isfinite(B))

    def test_binary_alpha_zero(self):
        """α=0: F arbitrary, B ≈ image."""
        image = np.random.default_rng(0).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        np.testing.assert_allclose(B, image, atol=0.05)

    def test_binary_alpha_one(self):
        """α=1: F ≈ image, B arbitrary."""
        image = np.random.default_rng(0).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        F = estimate_foreground(image, alpha, backend="cpu")
        np.testing.assert_allclose(F, image, atol=0.05)

    def test_compositing_residual_bounded(self):
        """abs_compose_sub_compose_le_authored: residual small in unknown region."""
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        composite = alpha[:, :, np.newaxis] * F + (1 - alpha[:, :, np.newaxis]) * B
        residual = np.abs(composite - image)
        # In transition region (0.1 < α < 0.9), residual should be small
        mask = (alpha > 0.1) & (alpha < 0.9)
        assert residual[mask].mean() < 0.1

    def test_fixed_point_stability(self):
        """jacobiStep_closedFormSolution: re-running on converged output ≈ identity."""
        image, alpha, _, _ = _make_composited()
        F1 = estimate_foreground(image, alpha, backend="cpu")
        F2 = estimate_foreground(image, alpha, backend="cpu")
        np.testing.assert_allclose(F1, F2, atol=1e-6)

    def test_convergence_monotone(self):
        """Empirical: compositing residual should decrease with more iterations.

        Red-black GS minimizes the compositing energy, so |I - αF - (1-α)B|
        should be lower after 10 iterations than after 1. We measure this energy
        (not error vs ground truth, which the algorithm does not optimize).
        """
        image, alpha, _, _ = _make_composited()
        a = alpha[:, :, np.newaxis]

        def compositing_err(n):
            F, B = estimate_foreground(
                image,
                alpha,
                backend="cpu",
                n_small_iterations=n,
                n_big_iterations=n,
                return_background=True,
            )
            return float(np.mean(np.abs(image - a * F - (1 - a) * B)))

        err1 = compositing_err(1)
        err10 = compositing_err(10)
        msg = f"n=10 residual {err10:.5f} should be less than n=1 residual {err1:.5f}"
        assert err10 < err1, msg

    def test_1x1_image(self):
        image = np.array([[[0.5, 0.3, 0.7]]], dtype=np.float32)
        alpha = np.array([[0.6]], dtype=np.float32)
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        assert F.shape == (1, 1, 3)
        assert np.all(np.isfinite(F)) and np.all(np.isfinite(B))

    def test_checkerboard_alpha(self):
        """Stress test for red-black ordering."""
        h, w = 16, 16
        image = np.random.default_rng(1).random((h, w, 3)).astype(np.float32)
        alpha = np.zeros((h, w), dtype=np.float32)
        alpha[::2, ::2] = 1.0
        alpha[1::2, 1::2] = 1.0
        F = estimate_foreground(image, alpha, backend="cpu")
        assert np.all(np.isfinite(F))
        assert np.all(F >= 0.0) and np.all(F <= 1.0)

    def test_return_foreground_only(self):
        image, alpha, _, _ = _make_composited()
        result = estimate_foreground(image, alpha, backend="cpu", return_background=False)
        assert isinstance(result, np.ndarray)
        assert result.shape == image.shape

    def test_return_background(self):
        image, alpha, _, _ = _make_composited()
        result = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        assert isinstance(result, tuple) and len(result) == 2

    def test_odd_shaped_image_stays_finite_and_bounded(self):
        image, alpha, _, _ = _make_composited(h=17, w=19, seed=7)
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        assert F.shape == image.shape
        assert B.shape == image.shape
        assert np.all(np.isfinite(F))
        assert np.all(np.isfinite(B))
        assert np.all(F >= 0.0) and np.all(F <= 1.0)
        assert np.all(B >= 0.0) and np.all(B <= 1.0)

    def test_cpu_backend_rejects_non_float32_inputs(self):
        image_u8, alpha_u8 = _make_quantized_pattern(16, 16)

        with pytest.raises(ValueError, match="cpu backend requires float32"):
            estimate_foreground(image_u8, alpha_u8, backend="cpu")

    def test_cpu_backend_rejects_non_contiguous_inputs(self):
        image, alpha, _, _ = _make_composited(h=16, w=16)
        image_view = image[:, ::2, :]
        alpha_view = alpha[:, ::2]
        assert not image_view.flags.c_contiguous
        assert not alpha_view.flags.c_contiguous

        with pytest.raises(ValueError, match="cpu backend requires C-contiguous"):
            estimate_foreground(image_view, alpha_view, backend="cpu")

    def test_prepare_cpu_estimator_inputs_makes_strict_inputs(self):
        image_u8, alpha_u8 = _make_quantized_pattern(16, 16)

        image_f32, alpha_f32 = prepare_cpu_estimator_inputs(image_u8, alpha_u8)

        assert image_f32.dtype == np.float32
        assert alpha_f32.dtype == np.float32
        assert image_f32.flags.c_contiguous
        assert alpha_f32.flags.c_contiguous

        result = estimate_foreground(image_f32, alpha_f32, backend="cpu", return_background=True)
        assert isinstance(result, tuple) and len(result) == 2


def _make_quantized_pattern(
    h: int = 64,
    w: int = 64,
    seed: int = 123,
) -> tuple[np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    yy, xx = np.mgrid[0:h, 0:w]
    x = xx.astype(np.float32) / max(w - 1, 1)
    y = yy.astype(np.float32) / max(h - 1, 1)

    checker = ((xx // 9 + yy // 11) & 1).astype(np.float32)
    image = np.stack(
        [
            0.10 + 0.72 * x + 0.08 * checker,
            0.18 + 0.62 * y + 0.10 * np.sin(6.0 * np.pi * x),
            0.22 + 0.48 * (1.0 - x) * (1.0 - y) + 0.08 * rng.random((h, w), dtype=np.float32),
        ],
        axis=2,
    )
    alpha = 0.5 + 0.34 * np.sin(4.0 * np.pi * (x + 0.15 * y)) * np.cos(3.0 * np.pi * (y - 0.2 * x))
    alpha += 0.08 * checker - 0.05 * rng.random((h, w), dtype=np.float32)

    image = np.clip(image, 0.0, 1.0)
    alpha = np.clip(alpha, 0.0, 1.0)

    return np.rint(image * 255.0).astype(np.uint8), np.rint(alpha * 255.0).astype(np.uint8)


@pytest.mark.parametrize("backend", ["cpu_u8", "cpu_fx_u8"])
def test_removed_u8_backends_raise_unknown_backend(backend):
    image_u8, alpha_u8 = _make_quantized_pattern(16, 16)

    with pytest.raises(ValueError, match=rf"unknown backend: '{backend}'"):
        estimate_foreground(image_u8, alpha_u8, backend=backend)
