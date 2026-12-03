from __future__ import annotations

import math
from dataclasses import dataclass
from typing import TYPE_CHECKING

import numpy as np

if TYPE_CHECKING:
    from numpy.typing import NDArray


@dataclass(frozen=True, slots=True)
class EstimatorParams:
    regularization: float = 5e-3
    gradient_weight: float = 0.1
    n_small_iterations: int = 10
    n_big_iterations: int = 2
    small_size: int = 32

    def __post_init__(self) -> None:
        if not math.isfinite(self.regularization) or self.regularization <= 0.0:
            msg = "regularization must be a finite positive value"
            raise ValueError(msg)
        if not math.isfinite(self.gradient_weight) or self.gradient_weight < 0.0:
            msg = "gradient_weight must be a finite non-negative value"
            raise ValueError(msg)
        if self.n_small_iterations < 0:
            msg = "n_small_iterations must be non-negative"
            raise ValueError(msg)
        if self.n_big_iterations < 0:
            msg = "n_big_iterations must be non-negative"
            raise ValueError(msg)
        if self.small_size < 1:
            msg = "small_size must be at least 1"
            raise ValueError(msg)


def validate_f32_params(params: EstimatorParams) -> tuple[float, float]:
    f32_max = float(np.finfo(np.float32).max)
    if params.regularization > f32_max:
        msg = "regularization underflows or overflows float32"
        raise ValueError(msg)
    if params.gradient_weight > f32_max:
        msg = "gradient_weight overflows float32"
        raise ValueError(msg)
    eps = float(np.float32(params.regularization))
    omega = float(np.float32(params.gradient_weight))
    if not math.isfinite(eps) or eps <= 0.0:
        msg = "regularization underflows or overflows float32"
        raise ValueError(msg)
    if not math.isfinite(omega) or omega < 0.0:
        msg = "gradient_weight overflows float32"
        raise ValueError(msg)
    return eps, omega


@dataclass(frozen=True, slots=True)
class LevelSpec:
    w: int
    h: int
    n_iter: int


def compute_level_schedule(w0: int, h0: int, params: EstimatorParams) -> list[LevelSpec]:
    if h0 <= 0 or w0 <= 0:
        msg = f"image dimensions must be positive, got {h0}x{w0}"
        raise ValueError(msg)
    if w0 <= 1 and h0 <= 1:
        return [LevelSpec(w=1, h=1, n_iter=params.n_small_iterations)]

    n_levels = (max(w0, h0) - 1).bit_length()
    schedule: list[LevelSpec] = []
    for i_level in range(n_levels + 1):
        w = round(w0 ** (i_level / n_levels))
        h = round(h0 ** (i_level / n_levels))
        n_iter = (
            params.n_small_iterations
            if w <= params.small_size and h <= params.small_size
            else params.n_big_iterations
        )
        schedule.append(LevelSpec(w=w, h=h, n_iter=n_iter))
    return schedule


def compute_initial_means(
    image: NDArray[np.floating], alpha: NDArray[np.floating]
) -> tuple[NDArray[np.floating], NDArray[np.floating]]:
    out_dtype = np.float64 if image.dtype == np.float64 else np.float32
    alpha_clamped = np.clip(alpha, 0.0, 1.0)
    fg_mask = alpha_clamped > 0.9
    bg_mask = alpha_clamped < 0.1
    if fg_mask.any():
        fg_mean = np.clip(image[fg_mask].mean(axis=0, dtype=np.float64), 0.0, 1.0).astype(out_dtype)
    else:
        fg_mean = np.zeros(3, dtype=out_dtype)
    if bg_mask.any():
        bg_mean = np.clip(image[bg_mask].mean(axis=0, dtype=np.float64), 0.0, 1.0).astype(out_dtype)
    else:
        bg_mean = np.zeros(3, dtype=out_dtype)
    return fg_mean, bg_mean
