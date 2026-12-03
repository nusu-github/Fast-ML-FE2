"""Error metrics for foreground estimation evaluation.

- SAD: Sum of Absolute Differences
- MSE: Mean Squared Error
- GRAD: Gradient error (Gaussian-filtered, per Rhemann et al. 2009)
"""

from __future__ import annotations

import math
from typing import TYPE_CHECKING

import numpy as np
from scipy.ndimage import correlate1d

if TYPE_CHECKING:
    from numpy.typing import NDArray


def sad_error(
    estimated: NDArray[np.floating],
    reference: NDArray[np.floating],
    weights: NDArray[np.floating],
    mask: NDArray[np.bool_],
) -> float:
    """Weighted sum of absolute differences on masked region."""
    if not np.any(mask):
        return 0.0
    est = np.asarray(estimated, dtype=np.float64)
    ref = np.asarray(reference, dtype=np.float64)
    w = np.asarray(weights, dtype=np.float64)
    diff = w[:, :, np.newaxis] * np.abs(est - ref)
    return float(np.sum(diff[mask], dtype=np.float64))


def mse_error(
    estimated: NDArray[np.floating],
    reference: NDArray[np.floating],
    weights: NDArray[np.floating],
    mask: NDArray[np.bool_],
) -> float:
    """Weighted mean squared error on masked region."""
    if not np.any(mask):
        return 0.0
    est = np.asarray(estimated, dtype=np.float64)
    ref = np.asarray(reference, dtype=np.float64)
    w = np.asarray(weights, dtype=np.float64)
    diff = w[:, :, np.newaxis] * np.square(est - ref)
    return float(np.mean(diff[mask], dtype=np.float64))


def _gaussian_gradient(image_2d: NDArray[np.floating], sigma: float) -> NDArray[np.float64]:
    """Gaussian-filtered gradient magnitude for a single channel."""
    if not math.isfinite(sigma) or sigma <= 0.0:
        msg = "sigma must be a finite positive value"
        raise ValueError(msg)
    r = max(1, int(3.0 * sigma))
    x = np.linspace(-r, r, 2 * r + 1, dtype=np.float64)
    g = np.zeros_like(x)
    dg = np.zeros_like(x)
    active = np.abs(x) < 40.0 * sigma
    if np.any(active):
        u = x[active] / sigma
        g_act = np.exp(-0.5 * np.square(u))
        g[active] = g_act
        dg[active] = -u * g_act
    norm_g = float(np.linalg.norm(g))
    norm_dg = float(np.linalg.norm(dg))
    if norm_g > 0.0:
        g /= norm_g
    if norm_dg > 0.0:
        dg /= norm_dg
    img = np.asarray(image_2d, dtype=np.float64)
    dx = correlate1d(correlate1d(img, dg, axis=1), g, axis=0)
    dy = correlate1d(correlate1d(img, dg, axis=0), g, axis=1)
    return np.hypot(dx, dy)


def gradient_error(
    estimated: NDArray[np.floating],
    reference: NDArray[np.floating],
    weights: NDArray[np.floating],
    mask: NDArray[np.bool_],
    *,
    sigma: float = 1.4,
) -> float:
    """Gradient error across all channels (Rhemann et al. 2009)."""
    if not math.isfinite(sigma) or sigma <= 0.0:
        msg = "sigma must be a finite positive value"
        raise ValueError(msg)
    if not np.any(mask):
        return 0.0
    w = np.asarray(weights, dtype=np.float64)
    total = 0.0
    for c in range(estimated.shape[2]):
        g_est = _gaussian_gradient(estimated[:, :, c], sigma)
        g_ref = _gaussian_gradient(reference[:, :, c], sigma)
        diff = w * np.square(g_est - g_ref)
        total += float(np.sum(diff[mask], dtype=np.float64))
    return total
