import numpy as np
import pytest

from fastmlfe2_eval.estimator import _cpu as cpu_backend
from fastmlfe2_eval.estimator import estimate_foreground
from fastmlfe2_eval.estimator._cpu import (
    _build_level_coefficients,
    _build_multilevel_shapes,
    _red_black_half_step,
    _resize_nearest_rgb,
    _resize_nearest_scalar,
    prepare_cpu_estimator_inputs,
)


def _build_coeffs(alpha: np.ndarray, eps: float, omega: float) -> np.ndarray:
    h, w = alpha.shape
    coeffs = np.empty((h, w, 5), dtype=alpha.dtype)
    _build_level_coefficients(alpha, float(eps), float(omega), coeffs)
    return coeffs


def _python_multilevel_shapes(h0: int, w0: int, small_size: int, n_small: int, n_big: int):
    max_dim = max(h0, w0)
    n_levels = 0 if max_dim <= 1 else int(np.ceil(np.log2(float(max_dim))))
    result = []
    for i_level in range(n_levels + 1):
        if max_dim <= 1:
            w, h, n_iter = 1, 1, n_small
        else:
            ratio = i_level / n_levels
            w = int(np.rint(np.power(float(w0), ratio)))
            h = int(np.rint(np.power(float(h0), ratio)))
            n_iter = n_small if w <= small_size and h <= small_size else n_big
        result.append((h, w, n_iter))
    return np.asarray(result, dtype=np.int32)


def _make_composited(h: int = 32, w: int = 32, seed: int = 42, dtype=np.float32):
    rng = np.random.default_rng(seed)
    F_true = rng.random((h, w, 3)).astype(dtype)
    B_true = rng.random((h, w, 3)).astype(dtype)
    alpha = rng.random((h, w)).astype(dtype)
    image = (alpha[:, :, np.newaxis] * F_true + (1 - alpha[:, :, np.newaxis]) * B_true).astype(
        dtype
    )
    return image, alpha, F_true, B_true


def test_cpu_backend_public_surface_is_minimal():
    assert cpu_backend.__all__ == [
        "estimate_multilevel_foreground_background",
        "prepare_cpu_estimator_inputs",
    ]


class TestResizeAndSchedule:
    def test_multilevel_shapes_match_policy(self):
        for h, w in [(17, 19), (1024, 1536), (1, 1)]:
            np.testing.assert_array_equal(
                _build_multilevel_shapes(h, w, 32, 10, 2),
                _python_multilevel_shapes(h, w, 32, 10, 2),
            )

    def test_resize_identity_upsample_downsample_and_1x1(self):
        src = np.random.default_rng(0).random((4, 4, 3)).astype(np.float32)
        dst = np.empty_like(src)
        _resize_nearest_rgb(dst, src)
        np.testing.assert_array_equal(dst, src)

        one = np.array([[[1.0, 0.0, 0.0]]], dtype=np.float32)
        up = np.empty((2, 2, 3), dtype=np.float32)
        _resize_nearest_rgb(up, one)
        np.testing.assert_array_equal(up, np.full((2, 2, 3), [1.0, 0.0, 0.0], dtype=np.float32))

        scalar = np.arange(16, dtype=np.float32).reshape(4, 4)
        down = np.empty((2, 2), dtype=np.float32)
        _resize_nearest_scalar(down, scalar)
        np.testing.assert_array_equal(down, [[0.0, 2.0], [8.0, 10.0]])

        one_out = np.empty((1, 1, 3), dtype=np.float32)
        _resize_nearest_rgb(one_out, np.ones((8, 8, 3), dtype=np.float32))
        np.testing.assert_array_equal(one_out[0, 0], [1.0, 1.0, 1.0])


class TestIdealKernel:
    def test_center_pixel_uniform_alpha(self):
        h, w = 3, 3
        F = np.full((h, w, 3), 0.6, dtype=np.float32)
        B = np.full((h, w, 3), 0.3, dtype=np.float32)
        image = np.full((h, w, 3), 0.8, dtype=np.float32)
        alpha = np.full((h, w), 0.5, dtype=np.float32)

        coeffs = _build_coeffs(alpha, 0.1, 0.0)
        _red_black_half_step(F, B, image, alpha, coeffs, 0)

        expected_F = 0.6 + 0.5 * 0.35 / 0.9
        expected_B = 0.3 + 0.5 * 0.35 / 0.9
        np.testing.assert_allclose(F[1, 1, 0], expected_F, atol=1e-6)
        np.testing.assert_allclose(B[1, 1, 0], expected_B, atol=1e-6)

    def test_exact_alpha_zero_and_one(self):
        h, w = 3, 3
        image = np.full((h, w, 3), 0.7, dtype=np.float32)

        F0 = np.full((h, w, 3), 0.5, dtype=np.float32)
        B0 = np.full((h, w, 3), 0.3, dtype=np.float32)
        alpha0 = np.zeros((h, w), dtype=np.float32)
        _red_black_half_step(F0, B0, image, alpha0, _build_coeffs(alpha0, 0.1, 0.0), 0)
        np.testing.assert_allclose(F0[1, 1, 0], 0.5, atol=1e-6)
        np.testing.assert_allclose(B0[1, 1, 0], 0.3 + 0.4 / 1.4, atol=1e-6)

        F1 = np.full((h, w, 3), 0.5, dtype=np.float32)
        B1 = np.full((h, w, 3), 0.3, dtype=np.float32)
        alpha1 = np.ones((h, w), dtype=np.float32)
        _red_black_half_step(F1, B1, image, alpha1, _build_coeffs(alpha1, 0.1, 0.0), 0)
        np.testing.assert_allclose(B1[1, 1, 0], 0.3, atol=1e-6)
        np.testing.assert_allclose(F1[1, 1, 0], 0.5 + 0.2 / 1.4, atol=1e-6)

    def test_red_black_independence(self):
        rng = np.random.default_rng(42)
        h, w = 8, 8
        F = rng.random((h, w, 3)).astype(np.float32)
        B = rng.random((h, w, 3)).astype(np.float32)
        image = rng.random((h, w, 3)).astype(np.float32)
        alpha = rng.random((h, w)).astype(np.float32)

        F_before = F.copy()
        B_before = B.copy()
        _red_black_half_step(F, B, image, alpha, _build_coeffs(alpha, 5e-3, 0.1), 0)

        for y in range(h):
            for x in range(w):
                if (x + y) % 2 == 1:
                    np.testing.assert_array_equal(F[y, x], F_before[y, x])
                    np.testing.assert_array_equal(B[y, x], B_before[y, x])

    def test_coefficients_match_hand_computed_and_degenerate_shapes(self):
        alpha = np.array(
            [[0.10, 0.20, 0.30], [0.40, 0.50, 0.60], [0.70, 0.80, 0.90]],
            dtype=np.float32,
        )
        eps, omega = 0.1, 0.5
        coeffs = _build_coeffs(alpha, eps, omega)

        for y, x in [(0, 0), (0, 1), (1, 1)]:
            a0 = float(alpha[y, x])
            a1 = 1.0 - a0
            xl, xr = max(0, x - 1), min(2, x + 1)
            yu, yd = max(0, y - 1), min(2, y + 1)
            ws = [
                eps + omega * abs(a0 - float(alpha[y, xl])),
                eps + omega * abs(a0 - float(alpha[y, xr])),
                eps + omega * abs(a0 - float(alpha[yu, x])),
                eps + omega * abs(a0 - float(alpha[yd, x])),
            ]
            W = sum(ws)
            D = W + a0 * a0 + a1 * a1
            np.testing.assert_allclose(coeffs[y, x, 3], a0 / D, atol=1e-6)
            np.testing.assert_allclose(coeffs[y, x, 4], a1 / D, atol=1e-6)

        for deg in (
            np.array([[0.5]], dtype=np.float32),
            np.array([[0.1, 0.9]], dtype=np.float32),
            np.array([[0.1], [0.9]], dtype=np.float32),
            np.array([[0.2, 0.4, 0.6], [0.8, 0.3, 0.5]], dtype=np.float32),
        ):
            assert np.all(np.isfinite(_build_coeffs(deg, 5e-3, 0.1)))


class TestCPUProperties:
    @pytest.mark.parametrize("backend", ["cpu", "cpu_f64"])
    def test_output_in_01_and_finite(self, backend):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend=backend, return_background=True)
        expected_dtype = np.float64 if backend == "cpu_f64" else np.float32
        assert F.dtype == expected_dtype and B.dtype == expected_dtype
        assert np.all(np.isfinite(F)) and np.all(np.isfinite(B))
        assert np.all((F >= 0.0) & (F <= 1.0))
        assert np.all((B >= 0.0) & (B <= 1.0))

    def test_binary_alpha_zero_and_one(self):
        image = np.random.default_rng(0).random((16, 16, 3)).astype(np.float32)
        _F0, B0 = estimate_foreground(
            image, np.zeros((16, 16), dtype=np.float32), backend="cpu", return_background=True
        )
        np.testing.assert_allclose(B0, image, atol=0.05)

        F1 = estimate_foreground(image, np.ones((16, 16), dtype=np.float32), backend="cpu")
        np.testing.assert_allclose(F1, image, atol=0.05)

    def test_compositing_residual_bounded(self):
        image, alpha, _, _ = _make_composited()
        F, B = estimate_foreground(image, alpha, backend="cpu", return_background=True)
        composite = alpha[:, :, np.newaxis] * F + (1 - alpha[:, :, np.newaxis]) * B
        mask = (alpha > 0.1) & (alpha < 0.9)
        assert np.abs(composite - image)[mask].mean() < 0.1

    def test_fixed_point_stability(self):
        """An extra red-black sweep on a converged solution leaves it unchanged."""
        image, alpha, _, _ = _make_composited(h=16, w=16, seed=7)
        F, B = estimate_foreground(
            image,
            alpha,
            backend="cpu",
            n_small_iterations=200,
            n_big_iterations=200,
            return_background=True,
        )
        F_next = F.copy()
        B_next = B.copy()
        coeffs = _build_coeffs(alpha, 5e-3, 0.1)
        _red_black_half_step(F_next, B_next, image, alpha, coeffs, 0)
        _red_black_half_step(F_next, B_next, image, alpha, coeffs, 1)
        np.testing.assert_allclose(F_next, F, atol=1e-5)
        np.testing.assert_allclose(B_next, B, atol=1e-5)

    def test_convergence_monotone(self):
        image, alpha, _, _ = _make_composited()
        a = alpha[:, :, np.newaxis]

        def compositing_err(n: int) -> float:
            F, B = estimate_foreground(
                image,
                alpha,
                backend="cpu",
                n_small_iterations=n,
                n_big_iterations=n,
                return_background=True,
            )
            return float(np.mean(np.abs(image - a * F - (1 - a) * B)))

        assert compositing_err(10) < compositing_err(1)

    def test_1x1_odd_checkerboard_and_zero_iterations(self):
        image_1x1 = np.array([[[0.5, 0.3, 0.7]]], dtype=np.float32)
        alpha_1x1 = np.array([[0.6]], dtype=np.float32)
        F, B = estimate_foreground(image_1x1, alpha_1x1, backend="cpu", return_background=True)
        assert F.shape == (1, 1, 3) and np.all(np.isfinite(F)) and np.all(np.isfinite(B))

        image_odd, alpha_odd, _, _ = _make_composited(h=17, w=19, seed=7)
        F_odd, B_odd = estimate_foreground(
            image_odd, alpha_odd, backend="cpu", return_background=True
        )
        assert F_odd.shape == image_odd.shape
        assert np.all(np.isfinite(F_odd)) and np.all((F_odd >= 0.0) & (F_odd <= 1.0))
        assert np.all(np.isfinite(B_odd)) and np.all((B_odd >= 0.0) & (B_odd <= 1.0))

        F_z, B_z = estimate_foreground(
            image_odd,
            alpha_odd,
            backend="cpu",
            n_small_iterations=0,
            n_big_iterations=0,
            return_background=True,
        )
        assert np.all(np.isfinite(F_z)) and np.all(np.isfinite(B_z))

    def test_input_contract_guards(self):
        image, alpha, _, _ = _make_composited(h=16, w=16)
        with pytest.raises(ValueError, match="cpu backend requires float32"):
            estimate_foreground(
                (image * 255).astype(np.uint8), (alpha * 255).astype(np.uint8), backend="cpu"
            )

        with pytest.raises(ValueError, match="cpu backend requires C-contiguous"):
            estimate_foreground(image[:, ::2, :], alpha[:, ::2], backend="cpu")

        im_f32, al_f32 = prepare_cpu_estimator_inputs(image[:, ::2, :], alpha[:, ::2])
        assert im_f32.dtype == np.float32 and im_f32.flags.c_contiguous
        F, B = estimate_foreground(im_f32, al_f32, backend="cpu", return_background=True)
        assert F.shape == im_f32.shape and B.shape == im_f32.shape


@pytest.mark.parametrize("backend", ["cpu_u8", "cpu_fx_u8"])
def test_removed_u8_backends_raise_unknown_backend(backend):
    image, alpha, _, _ = _make_composited(h=8, w=8)
    with pytest.raises(ValueError, match=rf"unknown backend: '{backend}'"):
        estimate_foreground(image, alpha, backend=backend)
