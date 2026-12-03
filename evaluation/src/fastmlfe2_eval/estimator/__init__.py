from __future__ import annotations

from typing import TYPE_CHECKING

import numpy as np

from fastmlfe2_eval.estimator._types import EstimatorParams, validate_f32_params

if TYPE_CHECKING:
    from numpy.typing import NDArray


def _detect_backend() -> str:
    try:
        import cupy as cp

        if cp.cuda.runtime.getDeviceCount() > 0:
            return "gpu"
    except Exception:
        pass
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
) -> (
    NDArray[np.float32]
    | NDArray[np.float64]
    | tuple[NDArray[np.float32], NDArray[np.float32]]
    | tuple[NDArray[np.float64], NDArray[np.float64]]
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
    if image.shape[0] == 0 or image.shape[1] == 0:
        msg = f"image and alpha must be non-empty, got shape {alpha.shape}"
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

        foreground, background = estimate_multilevel_foreground_background(image, alpha, params)
    elif backend == "cpu_f64":
        from fastmlfe2_eval.estimator._cpu import estimate_multilevel_foreground_background

        with np.errstate(over="ignore"):
            image_f64 = np.ascontiguousarray(image, dtype=np.float64)
            alpha_f64 = np.ascontiguousarray(alpha, dtype=np.float64)
        foreground, background = estimate_multilevel_foreground_background(
            image_f64, alpha_f64, params
        )
    elif backend == "gpu":
        validate_f32_params(params)
        with np.errstate(over="ignore"):
            image_f32 = np.ascontiguousarray(image, dtype=np.float32)
            alpha_f32 = np.ascontiguousarray(alpha, dtype=np.float32)
        if not (np.all(np.isfinite(image_f32)) and np.all(np.isfinite(alpha_f32))):
            msg = "image and alpha must contain only finite values"
            raise ValueError(msg)
        try:
            from fastmlfe2_eval.estimator._gpu import estimate_fb_ml
        except ImportError:
            msg = "backend='gpu' requires CuPy (pip install cupy-cuda12x)"
            raise RuntimeError(msg) from None

        foreground, background = estimate_fb_ml(image_f32, alpha_f32, params)
    else:
        msg = f"unknown backend: {backend!r}, expected 'auto', 'cpu', 'cpu_f64', or 'gpu'"
        raise ValueError(msg)

    if return_background:
        return foreground, background
    return foreground
