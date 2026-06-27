from __future__ import annotations

from typing import TYPE_CHECKING, cast

import numpy as np

from fastmlfe2_eval.estimator._types import EstimatorParams

if TYPE_CHECKING:
    from numpy.typing import NDArray


def _detect_backend() -> str:
    try:
        import cupy  # noqa: F401

        return "gpu"
    except ImportError:
        return "cpu"


def estimate_foreground(
    image: NDArray[np.floating],
    alpha: NDArray[np.floating],
    *,
    regularization: float = 5e-3,
    gradient_weight: float = 0.1,
    n_small_iterations: int = 10,
    n_big_iterations: int = 2,
    small_size: int = 32,
    backend: str = "auto",
    return_background: bool = False,
    to_numpy: bool = True,
) -> (
    NDArray[np.float32]
    | NDArray[np.uint8]
    | tuple[NDArray[np.float32], NDArray[np.float32]]
    | tuple[NDArray[np.uint8], NDArray[np.uint8]]
):
    if image.ndim != 3 or image.shape[2] != 3:
        msg = f"image must be h×w×3, got shape {image.shape}"
        raise ValueError(msg)
    if alpha.ndim != 2:
        msg = f"alpha must be h×w, got shape {alpha.shape}"
        raise ValueError(msg)
    if image.shape[:2] != alpha.shape:
        msg = f"shape mismatch: image {image.shape[:2]} vs alpha {alpha.shape}"
        raise ValueError(msg)

    params = EstimatorParams(
        regularization=regularization,
        gradient_weight=gradient_weight,
        n_small_iterations=n_small_iterations,
        n_big_iterations=n_big_iterations,
        small_size=small_size,
    )

    if backend == "auto":
        backend = _detect_backend()

    if backend == "cpu":
        if not to_numpy:
            msg = "to_numpy=False is only supported for GPU backends"
            raise ValueError(msg)
        from fastmlfe2_eval.estimator import _cpu as cpu_backend
        from fastmlfe2_eval.estimator._cpu import estimate_multilevel_foreground_background

        if image.dtype != np.float32 or alpha.dtype != np.float32:
            msg = (
                "cpu backend requires float32 image and alpha inputs; "
                "call prepare_cpu_estimator_inputs() for explicit conversion"
            )
            raise ValueError(msg)
        if not image.flags.c_contiguous or not alpha.flags.c_contiguous:
            msg = (
                "cpu backend requires C-contiguous image and alpha inputs; "
                "call prepare_cpu_estimator_inputs() for explicit conversion"
            )
            raise ValueError(msg)

        alpha_constant = cpu_backend._classify_alpha_constant(alpha)

        if not return_background and alpha_constant == 0:
            return np.zeros_like(image)

        if n_small_iterations == 0 and n_big_iterations == 0:
            foreground, background = estimate_multilevel_foreground_background(image, alpha, params)
            if return_background:
                return foreground, background
            return foreground

        if return_background and alpha_constant == 0:
            background = np.empty_like(image)
            cpu_backend._estimate_transparent_background(
                background,
                image,
                np.float32(regularization),
                int(n_small_iterations),
                int(n_big_iterations),
                int(small_size),
            )
            return np.zeros_like(image), background

        if alpha_constant == 1:
            foreground = np.empty_like(image)
            cpu_backend._estimate_opaque_foreground(
                foreground,
                image,
                np.float32(regularization),
                int(n_small_iterations),
                int(n_big_iterations),
                int(small_size),
            )
            if return_background:
                return foreground, np.zeros_like(image)
            return foreground

        foreground, background = estimate_multilevel_foreground_background(image, alpha, params)
    elif backend in {"gpu", "gpu_jacobi", "gpu_direct", "gpu_opaque", "gpu_transparent"}:
        try:
            import cupy as cp

            from fastmlfe2_eval.estimator._gpu import (
                _as_float32_device_flat,
                _check_binary_alpha_device,
                _device_alpha_endpoints_match,
                estimate_fb_ml,
                estimate_fb_ml_direct,
                estimate_fb_ml_jacobi,
                estimate_fb_ml_opaque,
                estimate_fb_ml_transparent,
            )
        except ImportError:
            msg = "backend='gpu' requires CuPy (pip install cupy-cuda12x)"
            raise RuntimeError(msg) from None

        if backend == "gpu" and not isinstance(alpha, cp.ndarray):
            from fastmlfe2_eval.estimator._gpu import _host_alpha_all_expected

            if _host_alpha_all_expected(alpha, 0.0):
                backend = "gpu_transparent"
            elif _host_alpha_all_expected(alpha, 1.0):
                backend = "gpu_opaque"
        elif (
            backend == "gpu"
            and isinstance(alpha, cp.ndarray)
            and not isinstance(image, cp.ndarray)
            and not return_background
        ):
            alpha_flat = _as_float32_device_flat(alpha)
            n = int(alpha.shape[0] * alpha.shape[1])
            if _device_alpha_endpoints_match(
                alpha_flat, n, 0.0
            ) and _check_binary_alpha_device(alpha_flat, n, 0.0):
                if to_numpy:
                    return np.zeros((image.shape[0], image.shape[1], 3), dtype=np.float32)
                foreground = cp.empty((image.shape[0], image.shape[1], 3), dtype=cp.float32)
                foreground.fill(0.0)
                return cast("NDArray[np.float32]", foreground)

        def as_gpu_float32(array):
            if isinstance(array, cp.ndarray):
                return cp.ascontiguousarray(array, dtype=cp.float32)
            return cp.asarray(np.ascontiguousarray(array, dtype=np.float32))

        estimator = {
            "gpu": estimate_fb_ml,
            "gpu_jacobi": estimate_fb_ml_jacobi,
            "gpu_direct": estimate_fb_ml_direct,
            "gpu_opaque": estimate_fb_ml_opaque,
            "gpu_transparent": estimate_fb_ml_transparent,
        }[backend]
        if (
            backend in {"gpu_opaque", "gpu_transparent"}
        ):
            image_f32 = cast("NDArray[np.float32]", image)
            alpha_f32 = cast("NDArray[np.float32]", alpha)
        elif isinstance(image, cp.ndarray) or isinstance(alpha, cp.ndarray):
            image_f32 = as_gpu_float32(image)
            alpha_f32 = as_gpu_float32(alpha)
        else:
            image_f32 = np.ascontiguousarray(image, dtype=np.float32)
            alpha_f32 = np.ascontiguousarray(alpha, dtype=np.float32)
        result = estimator(
            image_f32,
            alpha_f32,
            params,
            return_background=return_background,
            to_numpy=to_numpy,
        )
        if return_background:
            return cast("tuple[NDArray[np.float32], NDArray[np.float32]]", result)
        return cast("NDArray[np.float32]", result)
    else:
        msg = (
            f"unknown backend: {backend!r}, expected 'auto', 'cpu', 'gpu', "
            "'gpu_jacobi', 'gpu_direct', 'gpu_opaque', or 'gpu_transparent'"
        )
        raise ValueError(msg)

    if return_background:
        return foreground, background
    return foreground
