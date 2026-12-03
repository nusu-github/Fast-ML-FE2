import numpy as np
import pytest

try:
    import cupy as cp

    HAS_CUPY = cp.cuda.runtime.getDeviceCount() > 0
except Exception:
    HAS_CUPY = False

from fastmlfe2_eval.estimator import estimate_foreground

pytestmark = pytest.mark.skipif(not HAS_CUPY, reason="CUDA runtime/device not available")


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
    def test_output_in_01_and_finite(self):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        assert np.all(np.isfinite(F)) and np.all(np.isfinite(B))
        assert np.all((F >= 0.0) & (F <= 1.0))
        assert np.all((B >= 0.0) & (B <= 1.0))

    def test_binary_alpha_zero_and_one(self):
        image = np.random.default_rng(0).random((16, 16, 3)).astype(np.float32)
        _, B = estimate_foreground(
            image, np.zeros((16, 16), dtype=np.float32), backend="gpu", return_background=True
        )
        np.testing.assert_allclose(B, image, atol=0.05)

        F = estimate_foreground(image, np.ones((16, 16), dtype=np.float32), backend="gpu")
        np.testing.assert_allclose(F, image, atol=0.05)

    def test_convergence_monotone(self):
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

        assert compositing_err(10) < compositing_err(1)

    def test_fixed_point_stability(self):
        """Converged GPU output changes negligibly under additional iterations."""
        image, alpha, _, _ = _make_composited(h=16, w=16, seed=7)
        F_200, B_200 = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            n_small_iterations=200,
            n_big_iterations=200,
            return_background=True,
        )
        F_202, B_202 = estimate_foreground(
            image,
            alpha,
            backend="gpu",
            n_small_iterations=202,
            n_big_iterations=202,
            return_background=True,
        )
        np.testing.assert_allclose(F_202, F_200, atol=1e-5)
        np.testing.assert_allclose(B_202, B_200, atol=1e-5)

    def test_compositing_residual_bounded(self):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="gpu", return_background=True)
        composite = alpha[:, :, np.newaxis] * F + (1 - alpha[:, :, np.newaxis]) * B
        mask = (alpha > 0.1) & (alpha < 0.9)
        assert np.abs(composite - image)[mask].mean() < 0.1

    def test_1x1_and_non_multiple_of_32_and_zero_iter(self):
        image_1x1 = np.array([[[0.5, 0.3, 0.7]]], dtype=np.float32)
        alpha_1x1 = np.array([[0.6]], dtype=np.float32)
        F, B = estimate_foreground(image_1x1, alpha_1x1, backend="gpu", return_background=True)
        assert F.shape == (1, 1, 3) and np.all(np.isfinite(F)) and np.all(np.isfinite(B))

        image_odd = np.random.default_rng(55).random((37, 41, 3)).astype(np.float32)
        alpha_odd = np.random.default_rng(55).random((37, 41)).astype(np.float32)
        F_odd = estimate_foreground(image_odd, alpha_odd, backend="gpu")
        assert np.all(np.isfinite(F_odd)) and np.all((F_odd >= 0.0) & (F_odd <= 1.0))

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


class TestCPUGPUAgreement:
    def test_agreement_random_and_gradient(self):
        image, alpha, _, _ = _make_composited(h=32, w=32)
        F_cpu = estimate_foreground(image, alpha, backend="cpu")
        F_gpu = estimate_foreground(image, alpha, backend="gpu")
        np.testing.assert_allclose(F_cpu, F_gpu, atol=0.1)

        grad_alpha = np.linspace(0, 1, 32, dtype=np.float32)[np.newaxis, :].repeat(32, axis=0)
        F_c, B_c = estimate_foreground(image, grad_alpha, backend="cpu", return_background=True)
        F_g, B_g = estimate_foreground(image, grad_alpha, backend="gpu", return_background=True)
        np.testing.assert_allclose(F_c, F_g, atol=0.1)
        np.testing.assert_allclose(B_c, B_g, atol=0.1)
