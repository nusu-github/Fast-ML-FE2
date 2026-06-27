import numpy as np
import pytest

try:
    import cupy  # noqa: F401

    HAS_CUPY = True
except ImportError:
    HAS_CUPY = False

from fastmlfe2_eval.estimator import estimate_foreground

pytestmark = pytest.mark.skipif(not HAS_CUPY, reason="CuPy not available")


def _make_composited(h=32, w=32, seed=42):
    rng = np.random.default_rng(seed)
    F_true = rng.random((h, w, 3)).astype(np.float32)
    B_true = rng.random((h, w, 3)).astype(np.float32)
    alpha = rng.random((h, w)).astype(np.float32)
    image = (alpha[:, :, np.newaxis] * F_true + (1 - alpha[:, :, np.newaxis]) * B_true).astype(
        np.float32
    )
    return image, alpha, F_true, B_true


class TestGPUProperties:
    def test_gpu_kernel_block_shape_uses_warp_aligned_rows(self):
        from fastmlfe2_eval.estimator import _gpu

        assert _gpu._BLOCK == (32, 8)

    def test_flatten_float32_view_reuses_c_contiguous_input(self):
        from fastmlfe2_eval.estimator._gpu import _flatten_float32_view

        image = np.zeros((8, 8, 3), dtype=np.float32)
        flat = _flatten_float32_view(image)

        assert flat.shape == (8 * 8 * 3,)
        assert np.shares_memory(flat, image)

    def test_foreground_only_copies_one_device_result(self, monkeypatch):
        """Foreground-only calls should not download the background array."""
        import cupy as cp

        image, alpha, _, _ = _make_composited(h=16, w=16)
        calls = 0
        original_asnumpy = cp.asnumpy

        def counting_asnumpy(*args, **kwargs):
            nonlocal calls
            calls += 1
            return original_asnumpy(*args, **kwargs)

        monkeypatch.setattr(cp, "asnumpy", counting_asnumpy)
        foreground = estimate_foreground(image, alpha, backend="gpu", return_background=False)

        assert foreground.shape == image.shape
        assert calls == 1

    def test_gpu_estimator_does_not_zero_initialize_work_buffers(self, monkeypatch):
        import cupy as cp

        image, alpha, _, _ = _make_composited(h=16, w=16)

        def fail_zeros(*args, **kwargs):
            raise AssertionError("work buffers should use cp.empty, not cp.zeros")

        monkeypatch.setattr(cp, "zeros", fail_zeros)

        foreground = estimate_foreground(image, alpha, backend="gpu", return_background=False)

        assert foreground.shape == image.shape

    def test_gpu_can_return_device_foreground_without_host_copy(self, monkeypatch):
        import cupy as cp

        image, alpha, _, _ = _make_composited(h=16, w=16)

        def fail_asnumpy(*args, **kwargs):
            raise AssertionError("to_numpy=False should not copy results to host")

        monkeypatch.setattr(cp, "asnumpy", fail_asnumpy)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_accepts_device_inputs_without_host_contiguous_conversion(self, monkeypatch):
        import cupy as cp

        image, alpha, _, _ = _make_composited(h=16, w=16)
        image_device = cp.asarray(image)
        alpha_device = cp.asarray(alpha)

        def fail_ascontiguousarray(*args, **kwargs):
            raise AssertionError("CuPy inputs should stay on device")

        monkeypatch.setattr(np, "ascontiguousarray", fail_ascontiguousarray)

        foreground = estimate_foreground(
            image_device,
            alpha_device,
            backend="gpu",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_accepts_mixed_device_alpha_generic_inputs(self):
        import cupy as cp

        image, alpha, _, _ = _make_composited(h=16, w=16)
        alpha_device = cp.asarray(alpha)

        foreground = estimate_foreground(
            image,
            alpha_device,
            backend="gpu",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_accepts_mixed_device_image_generic_inputs(self):
        import cupy as cp

        image, alpha, _, _ = _make_composited(h=16, w=16)
        image_device = cp.asarray(image)

        foreground = estimate_foreground(
            image_device,
            alpha,
            backend="gpu",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_estimator_does_not_use_host_initial_mean_helper(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image, alpha, _, _ = _make_composited(h=16, w=16)

        def fail_compute_initial_means(*args, **kwargs):
            raise AssertionError("GPU backend should compute initial means on device")

        monkeypatch.setattr(
            _gpu,
            "compute_initial_means",
            fail_compute_initial_means,
            raising=False,
        )

        foreground = estimate_foreground(image, alpha, backend="gpu", return_background=False)

        assert foreground.shape == image.shape

    def test_device_initial_means_avoid_scalar_mask_synchronization(self, monkeypatch):
        import cupy as cp

        from fastmlfe2_eval.estimator._gpu import (
            _as_float32_device_flat,
            _compute_initial_means_device,
        )

        image, alpha, _, _ = _make_composited(h=16, w=16)
        d_image = _as_float32_device_flat(image)
        d_alpha = _as_float32_device_flat(alpha)

        def fail_any(*args, **kwargs):
            raise AssertionError("device initial means should use one-pass reduction")

        monkeypatch.setattr(cp, "any", fail_any)

        fg_mean, bg_mean = _compute_initial_means_device(d_image, d_alpha, alpha.size)

        assert fg_mean.shape == (3,)
        assert bg_mean.shape == (3,)

    def test_gpu_estimator_skips_identity_input_level_resize(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image, alpha, _, _ = _make_composited(h=16, w=16)
        original_resize = _gpu._resize

        def fail_identity_input_resize(dst, src, w_src, h_src, w_dst, h_dst, depth):
            if w_src == w_dst and h_src == h_dst and depth in {1, 3}:
                raise AssertionError("input image/alpha identity resize should be skipped")
            return original_resize(dst, src, w_src, h_src, w_dst, h_dst, depth)

        monkeypatch.setattr(_gpu, "_resize", fail_identity_input_resize)

        foreground = estimate_foreground(image, alpha, backend="gpu", return_background=False)

        assert foreground.shape == image.shape

    def test_gpu_estimator_skips_level_inputs_when_iterations_are_zero(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image, alpha, _, _ = _make_composited(h=16, w=16)

        def fail_level_input_buffers(*args, **kwargs):
            raise AssertionError("zero-iteration levels should not resize image/alpha inputs")

        monkeypatch.setattr(_gpu, "_level_input_buffers", fail_level_input_buffers)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            return_background=False,
            n_small_iterations=0,
            n_big_iterations=0,
        )

        assert foreground.shape == image.shape

    def test_gpu_estimator_short_circuits_all_zero_iteration_schedule(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu
        from fastmlfe2_eval.estimator._types import compute_initial_means

        image, alpha, _, _ = _make_composited(h=16, w=16)
        expected_fg, expected_bg = compute_initial_means(image, alpha)

        def fail_resize(*args, **kwargs):
            raise AssertionError("all-zero iteration schedules should not resize levels")

        monkeypatch.setattr(_gpu, "_resize", fail_resize)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            return_background=True,
            n_small_iterations=0,
            n_big_iterations=0,
        )

        expected_foreground = np.broadcast_to(expected_fg.reshape(1, 1, 3), foreground.shape)
        expected_background = np.broadcast_to(expected_bg.reshape(1, 1, 3), background.shape)
        np.testing.assert_allclose(foreground, expected_foreground, atol=1e-6)
        np.testing.assert_allclose(background, expected_background, atol=1e-6)

    def test_output_in_01(self):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        assert np.all(F >= 0.0) and np.all(F <= 1.0)
        assert np.all(B >= 0.0) and np.all(B <= 1.0)

    def test_no_nan_inf(self):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        assert np.all(np.isfinite(F)) and np.all(np.isfinite(B))

    def test_binary_alpha_zero(self):
        image = np.random.default_rng(0).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        np.testing.assert_allclose(B, image, atol=0.05)

    def test_gpu_backend_dispatches_host_zero_alpha_to_transparent_specialization(
        self,
        monkeypatch,
    ):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260827).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)

        def fail_generic(*args, **kwargs):
            raise AssertionError("all-zero host alpha should use transparent GPU specialization")

        def fail_device_upload(*args, **kwargs):
            raise AssertionError("transparent foreground-only dispatch should not upload image")

        monkeypatch.setattr(_gpu, "estimate_fb_ml", fail_generic)
        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_device_upload)

        foreground = estimate_foreground(image, alpha, backend="gpu", return_background=False)

        np.testing.assert_array_equal(foreground, np.zeros_like(image))

    def test_gpu_backend_device_zero_alpha_foreground_only_skips_image_conversion(
        self,
        monkeypatch,
    ):
        import cupy as cp

        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260831).random((16, 16, 3)).astype(np.float64)
        alpha = cp.zeros((16, 16), dtype=cp.float32)
        original_ascontiguousarray = cp.ascontiguousarray

        def fail_image_conversion(array, *args, **kwargs):
            if array is image:
                raise AssertionError("device zero alpha foreground-only path should skip image")
            return original_ascontiguousarray(array, *args, **kwargs)

        def fail_generic(*args, **kwargs):
            raise AssertionError("device zero alpha foreground-only path should skip generic GPU")

        monkeypatch.setattr(cp, "ascontiguousarray", fail_image_conversion)
        monkeypatch.setattr(_gpu, "estimate_fb_ml", fail_generic)

        foreground = estimate_foreground(image, alpha, backend="gpu", return_background=False)

        assert foreground.dtype == np.float32
        np.testing.assert_array_equal(foreground, np.zeros((16, 16, 3), dtype=np.float32))

    def test_gpu_backend_device_inputs_foreground_only_skip_alpha_endpoint_copy(
        self,
        monkeypatch,
    ):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = cp.full((16, 16), 0.5, dtype=cp.float32)

        def fail_asnumpy(*args, **kwargs):
            raise AssertionError("device-resident generic GPU path should not copy alpha endpoints")

        monkeypatch.setattr(cp, "asnumpy", fail_asnumpy)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_binary_alpha_one(self):
        image = np.random.default_rng(0).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        F = estimate_foreground(image, alpha, backend="gpu")
        np.testing.assert_allclose(F, image, atol=0.05)

    def test_gpu_backend_dispatches_host_one_alpha_to_opaque_specialization(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260828).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)

        def fail_generic(*args, **kwargs):
            raise AssertionError("all-one host alpha should use opaque GPU specialization")

        monkeypatch.setattr(_gpu, "estimate_fb_ml", fail_generic)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            return_background=True,
        )

        assert foreground.shape == image.shape
        np.testing.assert_array_equal(background, np.zeros_like(image))

    def test_convergence_monotone(self):
        """Compositing residual decreases with more in-place sweep iterations."""
        image, alpha, _, _ = _make_composited()
        a = alpha[:, :, np.newaxis]

        def compositing_err(n):
            F, B = estimate_foreground(
                image,
                alpha,
                backend="gpu",
                n_small_iterations=n,
                n_big_iterations=n,
                return_background=True,
            )
            return float(np.mean(np.abs(image - a * F - (1 - a) * B)))

        err1 = compositing_err(1)
        err10 = compositing_err(10)
        assert err10 < err1, f"n=10 residual {err10:.5f} should be < n=1 residual {err1:.5f}"

    def test_fixed_point_stability(self):
        image, alpha, _, _ = _make_composited()
        F1 = estimate_foreground(image, alpha, backend="gpu")
        F2 = estimate_foreground(image, alpha, backend="gpu")
        np.testing.assert_allclose(F1, F2, atol=1e-5)

    def test_compositing_residual_bounded(self):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        composite = alpha[:, :, np.newaxis] * F + (1 - alpha[:, :, np.newaxis]) * B
        residual = np.abs(composite - image)
        mask = (alpha > 0.1) & (alpha < 0.9)
        assert residual[mask].mean() < 0.1

    def test_1x1_image(self):
        image = np.array([[[0.5, 0.3, 0.7]]], dtype=np.float32)
        alpha = np.array([[0.6]], dtype=np.float32)
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        assert F.shape == (1, 1, 3)
        assert np.all(np.isfinite(F)) and np.all(np.isfinite(B))

    def test_zero_iterations_matches_cpu(self):
        image, alpha, _, _ = _make_composited(h=16, w=16)
        F_cpu, B_cpu = estimate_foreground(
            image,
            alpha,
            backend="cpu",
            n_small_iterations=0,
            n_big_iterations=0,
            return_background=True,
        )
        F_gpu, B_gpu = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            n_small_iterations=0,
            n_big_iterations=0,
            return_background=True,
        )
        np.testing.assert_allclose(F_gpu, F_cpu, atol=1e-6)
        np.testing.assert_allclose(B_gpu, B_cpu, atol=1e-6)

    def test_checkerboard_alpha(self):
        h, w = 16, 16
        image = np.random.default_rng(1).random((h, w, 3)).astype(np.float32)
        alpha = np.zeros((h, w), dtype=np.float32)
        alpha[::2, ::2] = 1.0
        alpha[1::2, 1::2] = 1.0
        F = estimate_foreground(image, alpha, backend="gpu")
        assert np.all(np.isfinite(F))
        assert np.all(F >= 0.0) and np.all(F <= 1.0)

    def test_non_multiple_of_32(self):
        """Tiled kernel must handle images not aligned to 32×32 tile boundaries."""
        image = np.random.default_rng(55).random((37, 41, 3)).astype(np.float32)
        alpha = np.random.default_rng(55).random((37, 41)).astype(np.float32)
        F = estimate_foreground(image, alpha, backend="gpu")
        assert np.all(np.isfinite(F))
        assert np.all(F >= 0.0) and np.all(F <= 1.0)


class TestMetricRegression:
    """SAD/MSE/GRAD regression on known ground-truth composited images."""

    def test_sad_mse_grad_reasonable(self):
        from fastmlfe2_eval.metrics import gradient_error, mse_error, sad_error

        image, alpha, F_true, B_true = _make_composited(h=64, w=64)
        F_est, _B_est = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        mask = (alpha > 0.0) & (alpha < 1.0)
        weights = np.ones_like(alpha)

        sad = sad_error(F_est, F_true, weights, mask)
        mse = mse_error(F_est, F_true, weights, mask)
        grad = gradient_error(F_est, F_true, weights, mask)

        # Loose sanity bounds — verifies estimator runs and is better than all-zeros.
        # With random alpha the problem is ill-posed (F_true unrecoverable),
        # so error vs ground truth is expected to be large.
        assert sad < 5000.0, f"SAD too large: {sad}"
        assert mse < 0.5, f"MSE too large: {mse}"
        assert grad < 5000.0, f"GRAD too large: {grad}"


class TestCPUGPUAgreement:
    """Both backends implement the same mean-residual math."""

    def test_agreement_random(self):
        # CPU and GPU both use red-black sweeps, so the same iteration schedule
        # should converge to similar solutions.
        image, alpha, _, _ = _make_composited(h=32, w=32)
        F_cpu = estimate_foreground(image, alpha, backend="cpu")
        F_gpu = estimate_foreground(image, alpha, backend="gpu")
        np.testing.assert_allclose(F_cpu, F_gpu, atol=0.1)

    def test_agreement_binary_alpha(self):
        image = np.random.default_rng(7).random((16, 16, 3)).astype(np.float32)
        # Binary alpha: both backends should agree, except near the boundary row
        alpha = np.zeros((16, 16), dtype=np.float32)
        alpha[:8] = 1.0
        F_cpu = estimate_foreground(image, alpha, backend="cpu")
        F_gpu = estimate_foreground(image, alpha, backend="gpu")
        np.testing.assert_allclose(F_cpu, F_gpu, atol=0.1)

    def test_agreement_gradient_alpha(self):
        image = np.random.default_rng(13).random((32, 32, 3)).astype(np.float32)
        alpha = np.linspace(0, 1, 32, dtype=np.float32)[np.newaxis, :].repeat(32, axis=0)
        F_cpu, B_cpu = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        F_gpu, B_gpu = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        np.testing.assert_allclose(F_cpu, F_gpu, atol=0.1)
        np.testing.assert_allclose(B_cpu, B_gpu, atol=0.1)

    def test_gpu_jacobi_backend_matches_gpu_red_black(self):
        image, alpha, _, _ = _make_composited(h=32, w=32, seed=20260627)
        F_rb, B_rb = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        F_jacobi, B_jacobi = estimate_foreground(
            image,
            alpha,
            backend="gpu_jacobi",
            return_background=True,
        )

        np.testing.assert_allclose(F_jacobi, F_rb, atol=0.1)
        np.testing.assert_allclose(B_jacobi, B_rb, atol=0.1)

    def test_gpu_direct_backend_matches_gpu_jacobi(self):
        image, alpha, _, _ = _make_composited(h=32, w=32, seed=20260631)
        F_jacobi, B_jacobi = estimate_foreground(
            image,
            alpha,
            backend="gpu_jacobi",
            return_background=True,
        )
        F_direct, B_direct = estimate_foreground(
            image,
            alpha,
            backend="gpu_direct",
            return_background=True,
        )

        np.testing.assert_allclose(F_direct, F_jacobi, atol=1e-2)
        np.testing.assert_allclose(B_direct, B_jacobi, atol=1e-2)

    def test_gpu_opaque_backend_matches_gpu_for_all_one_alpha(self):
        image = np.random.default_rng(20260701).random((32, 32, 3)).astype(np.float32)
        alpha = np.ones((32, 32), dtype=np.float32)

        F_gpu, B_gpu = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        F_opaque, B_opaque = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=True,
        )

        np.testing.assert_allclose(F_opaque, F_gpu, atol=1e-6)
        np.testing.assert_allclose(B_opaque, B_gpu, atol=1e-6)

    def test_gpu_opaque_backend_rejects_non_opaque_alpha(self):
        image = np.random.default_rng(20260702).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        alpha[0, 0] = 0.5

        with pytest.raises(ValueError, match="requires alpha to be exactly 1"):
            estimate_foreground(image, alpha, backend="gpu_opaque", return_background=True)

    def test_gpu_opaque_backend_fuses_binary_check_and_initial_mean(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260710).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)

        def fail_generic_initial_means(*args, **kwargs):
            raise AssertionError("opaque backend should fuse alpha check and initial mean")

        monkeypatch.setattr(_gpu, "_compute_initial_means_device", fail_generic_initial_means)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=False,
        )

        assert foreground.shape == image.shape

    def test_gpu_opaque_numpy_alpha_check_stays_on_host(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260720).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        original_as_float32_device_flat = _gpu._as_float32_device_flat

        def fail_alpha_upload(array):
            if array is alpha:
                raise AssertionError("opaque NumPy alpha check should stay on host")
            return original_as_float32_device_flat(array)

        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_alpha_upload)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=False,
        )

        assert foreground.shape == image.shape

    def test_gpu_opaque_numpy_alpha_rejects_first_mismatch_without_full_scan(self, monkeypatch):
        image = np.random.default_rng(20260818).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        alpha[0, 0] = 0.0

        def fail_all(*args, **kwargs):
            raise AssertionError("first mismatch should reject before scanning all alpha values")

        monkeypatch.setattr(np, "all", fail_all)

        with pytest.raises(ValueError, match="requires alpha to be exactly 1"):
            estimate_foreground(image, alpha, backend="gpu_opaque", return_background=False)

    def test_gpu_opaque_numpy_alpha_rejects_last_mismatch_without_full_scan(self, monkeypatch):
        image = np.random.default_rng(20260820).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        alpha[-1, -1] = 0.0

        def fail_all(*args, **kwargs):
            raise AssertionError("endpoint mismatch should reject before scanning all alpha values")

        monkeypatch.setattr(np, "all", fail_all)

        with pytest.raises(ValueError, match="requires alpha to be exactly 1"):
            estimate_foreground(image, alpha, backend="gpu_opaque", return_background=False)

    def test_gpu_opaque_numpy_alpha_skips_api_contiguous_conversion(self, monkeypatch):
        image = np.random.default_rng(20260725).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float64)
        original_ascontiguousarray = np.ascontiguousarray

        def fail_alpha_conversion(array, *args, **kwargs):
            if array is alpha:
                raise AssertionError("opaque NumPy alpha check should not convert alpha")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(np, "ascontiguousarray", fail_alpha_conversion)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=False,
        )

        assert foreground.shape == image.shape

    def test_gpu_opaque_mixed_device_image_skips_alpha_conversion(self, monkeypatch):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = np.ones((16, 16), dtype=np.float64)
        original_ascontiguousarray = cp.ascontiguousarray

        def fail_alpha_conversion(array, *args, **kwargs):
            if array is alpha:
                raise AssertionError("opaque NumPy alpha check should not convert alpha")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(cp, "ascontiguousarray", fail_alpha_conversion)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=True,
        )

        assert foreground.shape == image.shape
        np.testing.assert_array_equal(background, np.zeros((16, 16, 3), dtype=np.float32))

    def test_gpu_opaque_mixed_device_alpha_uses_internal_image_upload(self, monkeypatch):
        import cupy as cp

        image = np.random.default_rng(20260729).random((16, 16, 3)).astype(np.float64)
        alpha = cp.ones((16, 16), dtype=cp.float32)
        original_ascontiguousarray = cp.ascontiguousarray

        def fail_image_conversion(array, *args, **kwargs):
            if array is image:
                raise AssertionError("opaque mixed-input path should not convert image in API")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(cp, "ascontiguousarray", fail_image_conversion)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=False,
        )

        assert foreground.shape == image.shape

    def test_gpu_opaque_device_inputs_skip_endpoint_host_copy(self, monkeypatch):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = cp.ones((16, 16), dtype=cp.float32)

        def fail_asnumpy(*args, **kwargs):
            raise AssertionError("device-resident opaque path should not copy alpha endpoints")

        monkeypatch.setattr(cp, "asnumpy", fail_asnumpy)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=True,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert isinstance(background, cp.ndarray)
        assert foreground.shape == image.shape
        assert background.shape == image.shape

    def test_gpu_opaque_mixed_device_alpha_first_mismatch_skips_image_upload(
        self,
        monkeypatch,
    ):
        import cupy as cp

        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260823).random((16, 16, 3)).astype(np.float32)
        alpha = cp.ones((16, 16), dtype=cp.float32)
        alpha[0, 0] = cp.float32(0.0)
        original_as_float32_device_flat = _gpu._as_float32_device_flat

        def fail_image_upload(array):
            if array is image:
                raise AssertionError("invalid device alpha should reject before image upload")
            return original_as_float32_device_flat(array)

        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_image_upload)

        with pytest.raises(ValueError, match="requires alpha to be exactly 1"):
            estimate_foreground(image, alpha, backend="gpu_opaque", return_background=True)

    def test_gpu_opaque_host_background_path_downloads_only_foreground(self, monkeypatch):
        import cupy as cp

        image = np.random.default_rng(20260715).random((16, 16, 3)).astype(np.float32)
        alpha = np.ones((16, 16), dtype=np.float32)
        calls = 0
        original_asnumpy = cp.asnumpy

        def counting_asnumpy(*args, **kwargs):
            nonlocal calls
            calls += 1
            return original_asnumpy(*args, **kwargs)

        monkeypatch.setattr(cp, "asnumpy", counting_asnumpy)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_opaque",
            return_background=True,
        )

        assert calls == 1
        assert foreground.shape == image.shape
        np.testing.assert_array_equal(background, np.zeros_like(image))

    def test_gpu_transparent_backend_matches_gpu_for_all_zero_alpha(self):
        image = np.random.default_rng(20260703).random((32, 32, 3)).astype(np.float32)
        alpha = np.zeros((32, 32), dtype=np.float32)

        F_gpu, B_gpu = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        F_transparent, B_transparent = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        np.testing.assert_allclose(F_transparent, F_gpu, atol=1e-6)
        np.testing.assert_allclose(B_transparent, B_gpu, atol=1e-6)

    def test_gpu_transparent_backend_rejects_non_transparent_alpha(self):
        image = np.random.default_rng(20260704).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        alpha[0, 0] = 0.5

        with pytest.raises(ValueError, match="requires alpha to be exactly 0"):
            estimate_foreground(image, alpha, backend="gpu_transparent", return_background=True)

    def test_gpu_transparent_numpy_alpha_rejects_first_mismatch_without_full_scan(
        self,
        monkeypatch,
    ):
        image = np.random.default_rng(20260819).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        alpha[0, 0] = 1.0

        def fail_all(*args, **kwargs):
            raise AssertionError("first mismatch should reject before scanning all alpha values")

        monkeypatch.setattr(np, "all", fail_all)

        with pytest.raises(ValueError, match="requires alpha to be exactly 0"):
            estimate_foreground(image, alpha, backend="gpu_transparent", return_background=True)

    def test_gpu_transparent_numpy_alpha_rejects_last_mismatch_without_full_scan(
        self,
        monkeypatch,
    ):
        image = np.random.default_rng(20260821).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        alpha[-1, -1] = 1.0

        def fail_all(*args, **kwargs):
            raise AssertionError("endpoint mismatch should reject before scanning all alpha values")

        monkeypatch.setattr(np, "all", fail_all)

        with pytest.raises(ValueError, match="requires alpha to be exactly 0"):
            estimate_foreground(image, alpha, backend="gpu_transparent", return_background=True)

    def test_gpu_transparent_foreground_only_does_not_upload_image(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260706).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        original_as_float32_device_flat = _gpu._as_float32_device_flat

        def fail_image_upload(array):
            if array is image:
                raise AssertionError("transparent foreground-only path should not upload image")
            return original_as_float32_device_flat(array)

        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_image_upload)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
        )

        np.testing.assert_array_equal(foreground, np.zeros_like(image))

    def test_gpu_transparent_foreground_only_numpy_result_stays_on_host(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260713).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)

        def fail_device_upload(*args, **kwargs):
            raise AssertionError("host transparent foreground-only path should not use device")

        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_device_upload)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
        )

        np.testing.assert_array_equal(foreground, np.zeros_like(image))

    def test_gpu_transparent_foreground_only_host_path_skips_image_conversion(self, monkeypatch):
        image = np.random.default_rng(20260716).random((16, 16, 3)).astype(np.float64)
        alpha = np.zeros((16, 16), dtype=np.float32)
        original_ascontiguousarray = np.ascontiguousarray

        def fail_image_conversion(array, *args, **kwargs):
            if array is image:
                raise AssertionError("transparent foreground-only path should not convert image")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(np, "ascontiguousarray", fail_image_conversion)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
        )

        assert foreground.dtype == np.float32
        np.testing.assert_array_equal(foreground, np.zeros((16, 16, 3), dtype=np.float32))

    def test_gpu_transparent_device_foreground_path_skips_image_conversion(self, monkeypatch):
        import cupy as cp

        image = np.random.default_rng(20260724).random((16, 16, 3)).astype(np.float64)
        alpha = np.zeros((16, 16), dtype=np.float32)
        original_ascontiguousarray = np.ascontiguousarray

        def fail_image_conversion(array, *args, **kwargs):
            if array is image:
                raise AssertionError("transparent foreground-only path should not convert image")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(np, "ascontiguousarray", fail_image_conversion)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_transparent_device_foreground_path_avoids_cupy_all(self, monkeypatch):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = cp.zeros((16, 16), dtype=cp.float32)

        def fail_all(*args, **kwargs):
            raise AssertionError("device transparent foreground check should avoid cp.all")

        monkeypatch.setattr(cp, "all", fail_all)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_transparent_device_foreground_small_path_avoids_cupy_all(self, monkeypatch):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = cp.zeros((16, 16), dtype=cp.float32)

        def fail_all(*args, **kwargs):
            raise AssertionError("device transparent foreground check should avoid cp.all")

        monkeypatch.setattr(cp, "all", fail_all)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert foreground.shape == image.shape

    def test_gpu_transparent_device_foreground_numpy_path_avoids_device_download(
        self,
        monkeypatch,
    ):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = cp.zeros((16, 16), dtype=cp.float32)

        def fail_asnumpy(*args, **kwargs):
            raise AssertionError("transparent device foreground host path should not download")

        monkeypatch.setattr(cp, "asnumpy", fail_asnumpy)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
        )

        assert isinstance(foreground, np.ndarray)
        np.testing.assert_array_equal(foreground, np.zeros((16, 16, 3), dtype=np.float32))

    def test_gpu_transparent_foreground_only_mixed_device_alpha_skips_image_conversion(
        self,
        monkeypatch,
    ):
        import cupy as cp

        image = np.random.default_rng(20260727).random((16, 16, 3)).astype(np.float64)
        alpha = cp.zeros((16, 16), dtype=cp.float32)
        original_ascontiguousarray = cp.ascontiguousarray

        def fail_image_conversion(array, *args, **kwargs):
            if array is image:
                raise AssertionError("transparent foreground-only path should not convert image")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(cp, "ascontiguousarray", fail_image_conversion)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
        )

        np.testing.assert_array_equal(foreground, np.zeros((16, 16, 3), dtype=np.float32))

    def test_gpu_transparent_mixed_device_alpha_first_mismatch_skips_image_upload(
        self,
        monkeypatch,
    ):
        import cupy as cp

        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260824).random((16, 16, 3)).astype(np.float32)
        alpha = cp.zeros((16, 16), dtype=cp.float32)
        alpha[0, 0] = cp.float32(1.0)
        original_as_float32_device_flat = _gpu._as_float32_device_flat

        def fail_image_upload(array):
            if array is image:
                raise AssertionError("invalid device alpha should reject before image upload")
            return original_as_float32_device_flat(array)

        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_image_upload)

        with pytest.raises(ValueError, match="requires alpha to be exactly 0"):
            estimate_foreground(image, alpha, backend="gpu_transparent", return_background=True)

    def test_gpu_transparent_device_inputs_skip_endpoint_host_copy(self, monkeypatch):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = cp.zeros((16, 16), dtype=cp.float32)

        def fail_asnumpy(*args, **kwargs):
            raise AssertionError("device-resident transparent path should not copy alpha endpoints")

        monkeypatch.setattr(cp, "asnumpy", fail_asnumpy)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
            to_numpy=False,
        )

        assert isinstance(foreground, cp.ndarray)
        assert isinstance(background, cp.ndarray)
        assert foreground.shape == image.shape
        assert background.shape == image.shape

    def test_gpu_transparent_foreground_only_mixed_device_image_skips_alpha_conversion(
        self,
        monkeypatch,
    ):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = np.zeros((16, 16), dtype=np.float64)
        original_ascontiguousarray = cp.ascontiguousarray

        def fail_alpha_conversion(array, *args, **kwargs):
            if array is alpha:
                raise AssertionError("transparent foreground-only path should not convert alpha")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(cp, "ascontiguousarray", fail_alpha_conversion)

        foreground = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=False,
        )

        np.testing.assert_array_equal(foreground, np.zeros((16, 16, 3), dtype=np.float32))

    def test_gpu_transparent_backend_fuses_binary_check_and_initial_mean(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260711).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)

        def fail_generic_initial_means(*args, **kwargs):
            raise AssertionError("transparent backend should fuse alpha check and initial mean")

        monkeypatch.setattr(_gpu, "_compute_initial_means_device", fail_generic_initial_means)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        assert foreground.shape == image.shape
        assert background.shape == image.shape

    def test_gpu_transparent_background_path_avoids_separate_alpha_check(self, monkeypatch):
        import cupy as cp

        image = np.random.default_rng(20260712).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        original_all = cp.all

        def fail_all(*args, **kwargs):
            raise AssertionError("transparent background path should fuse alpha check with mean")

        monkeypatch.setattr(cp, "all", fail_all)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        assert foreground.shape == image.shape
        assert background.shape == image.shape
        monkeypatch.setattr(cp, "all", original_all)

    def test_gpu_transparent_numpy_alpha_background_check_stays_on_host(self, monkeypatch):
        from fastmlfe2_eval.estimator import _gpu

        image = np.random.default_rng(20260722).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        original_as_float32_device_flat = _gpu._as_float32_device_flat

        def fail_alpha_upload(array):
            if array is alpha:
                raise AssertionError("transparent NumPy alpha check should stay on host")
            return original_as_float32_device_flat(array)

        monkeypatch.setattr(_gpu, "_as_float32_device_flat", fail_alpha_upload)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        assert foreground.shape == image.shape
        assert background.shape == image.shape

    def test_gpu_transparent_numpy_alpha_background_skips_api_contiguous_conversion(
        self,
        monkeypatch,
    ):
        image = np.random.default_rng(20260726).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float64)
        original_ascontiguousarray = np.ascontiguousarray

        def fail_alpha_conversion(array, *args, **kwargs):
            if array is alpha:
                raise AssertionError("transparent NumPy alpha check should not convert alpha")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(np, "ascontiguousarray", fail_alpha_conversion)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        assert foreground.shape == image.shape
        assert background.shape == image.shape

    def test_gpu_transparent_mixed_device_image_background_skips_alpha_conversion(
        self,
        monkeypatch,
    ):
        import cupy as cp

        image = cp.zeros((16, 16, 3), dtype=cp.float32)
        alpha = np.zeros((16, 16), dtype=np.float64)
        original_ascontiguousarray = cp.ascontiguousarray

        def fail_alpha_conversion(array, *args, **kwargs):
            if array is alpha:
                raise AssertionError("transparent NumPy alpha check should not convert alpha")
            return original_ascontiguousarray(array, *args, **kwargs)

        monkeypatch.setattr(cp, "ascontiguousarray", fail_alpha_conversion)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        np.testing.assert_array_equal(foreground, np.zeros((16, 16, 3), dtype=np.float32))
        assert background.shape == image.shape

    def test_gpu_transparent_host_background_path_downloads_only_background(self, monkeypatch):
        import cupy as cp

        image = np.random.default_rng(20260714).random((16, 16, 3)).astype(np.float32)
        alpha = np.zeros((16, 16), dtype=np.float32)
        calls = 0
        original_asnumpy = cp.asnumpy

        def counting_asnumpy(*args, **kwargs):
            nonlocal calls
            calls += 1
            return original_asnumpy(*args, **kwargs)

        monkeypatch.setattr(cp, "asnumpy", counting_asnumpy)

        foreground, background = estimate_foreground(
            image,
            alpha,
            backend="gpu_transparent",
            return_background=True,
        )

        assert calls == 1
        np.testing.assert_array_equal(foreground, np.zeros_like(image))
        assert background.shape == image.shape
