from __future__ import annotations

from typing import TYPE_CHECKING

import numpy as np

from fastmlfe2_eval.estimator import _cpu_impl
from fastmlfe2_eval.estimator._types import validate_f32_params

if TYPE_CHECKING:
    from numpy.typing import DTypeLike, NDArray

    from fastmlfe2_eval.estimator._types import EstimatorParams

_build_level_coefficients = _cpu_impl._build_level_coefficients
_red_black_half_step = _cpu_impl._red_black_half_step
_resize_nearest_rgb = _cpu_impl._resize_nearest_rgb
_resize_nearest_scalar = _cpu_impl._resize_nearest_scalar
_build_multilevel_shapes_flat = _cpu_impl._build_multilevel_shapes_flat

__all__ = [
    "estimate_multilevel_foreground_background",
    "prepare_cpu_estimator_inputs",
]


def _build_multilevel_shapes(
    height: int,
    width: int,
    small_size: int,
    n_small_iterations: int,
    n_big_iterations: int,
) -> np.ndarray:
    return np.asarray(
        _build_multilevel_shapes_flat(
            int(height),
            int(width),
            int(small_size),
            int(n_small_iterations),
            int(n_big_iterations),
        ),
        dtype=np.int32,
    ).reshape(-1, 3)


def prepare_cpu_estimator_inputs(
    input_image: NDArray[np.floating],
    input_alpha: NDArray[np.floating],
    *,
    dtype: DTypeLike = np.float32,
) -> tuple[NDArray[np.floating], NDArray[np.floating]]:
    target = np.dtype(dtype)
    return (
        np.ascontiguousarray(input_image, dtype=target),
        np.ascontiguousarray(input_alpha, dtype=target),
    )


def estimate_multilevel_foreground_background(
    input_image: NDArray[np.floating],
    input_alpha: NDArray[np.floating],
    params: EstimatorParams,
) -> tuple[NDArray[np.floating], NDArray[np.floating]]:
    if input_image.ndim != 3 or input_image.shape[2] != 3:
        msg = f"image must be h×w×3, got shape {input_image.shape}"
        raise ValueError(msg)
    if input_alpha.ndim != 2:
        msg = f"alpha must be h×w, got shape {input_alpha.shape}"
        raise ValueError(msg)
    if input_image.shape[:2] != input_alpha.shape:
        msg = f"shape mismatch: image {input_image.shape[:2]} vs alpha {input_alpha.shape}"
        raise ValueError(msg)
    if input_image.dtype != input_alpha.dtype or input_image.dtype not in (np.float32, np.float64):
        msg = "cpu backend requires matching float32 or float64 image and alpha inputs"
        raise ValueError(msg)
    if not input_image.flags.c_contiguous or not input_alpha.flags.c_contiguous:
        msg = "cpu backend requires C-contiguous image and alpha inputs"
        raise ValueError(msg)

    dtype = input_image.dtype
    foreground = np.empty_like(input_image, dtype=dtype)
    background = np.empty_like(input_image, dtype=dtype)

    if dtype == np.float32:
        eps, omega = validate_f32_params(params)
        _cpu_impl.estimate_multilevel_f32(
            foreground,
            background,
            input_image,
            input_alpha,
            eps,
            omega,
            int(params.n_small_iterations),
            int(params.n_big_iterations),
            int(params.small_size),
        )
    else:
        _cpu_impl.estimate_multilevel_f64(
            foreground,
            background,
            input_image,
            input_alpha,
            float(params.regularization),
            float(params.gradient_weight),
            int(params.n_small_iterations),
            int(params.n_big_iterations),
            int(params.small_size),
        )
    return foreground, background
