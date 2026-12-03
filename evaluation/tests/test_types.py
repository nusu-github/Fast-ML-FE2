import math

import numpy as np
import pytest

from fastmlfe2_eval.estimator._types import (
    EstimatorParams,
    compute_initial_means,
    compute_level_schedule,
)


def test_schedule_endpoints():
    schedule = compute_level_schedule(64, 32, EstimatorParams())
    assert schedule[0].w == 1 and schedule[0].h == 1
    assert schedule[-1].w == 64 and schedule[-1].h == 32


def test_schedule_monotone_growth():
    schedule = compute_level_schedule(640, 480, EstimatorParams())
    for i in range(1, len(schedule)):
        assert schedule[i].w >= schedule[i - 1].w
        assert schedule[i].h >= schedule[i - 1].h


def test_schedule_small_vs_big_iterations():
    params = EstimatorParams(n_small_iterations=10, n_big_iterations=2, small_size=32)
    schedule = compute_level_schedule(256, 256, params)
    for lvl in schedule:
        expected = 10 if lvl.w <= 32 and lvl.h <= 32 else 2
        assert lvl.n_iter == expected


def test_schedule_max_growth_factor():
    schedule = compute_level_schedule(1024, 768, EstimatorParams())
    for i in range(1, len(schedule)):
        assert schedule[i].w <= 2 * schedule[i - 1].w + 1
        assert schedule[i].h <= 2 * schedule[i - 1].h + 1


def test_schedule_1x1_image():
    schedule = compute_level_schedule(1, 1, EstimatorParams())
    assert len(schedule) == 1
    assert schedule[0].w == 1 and schedule[0].h == 1


@pytest.mark.parametrize(("w0", "h0"), [(0, 4), (4, 0), (-1, 4), (4, -1)])
def test_schedule_rejects_non_positive_dims(w0, h0):
    with pytest.raises(ValueError, match="image dimensions must be positive"):
        compute_level_schedule(w0, h0, EstimatorParams())


def test_initial_means_pure_foreground():
    image = np.full((4, 4, 3), 0.5, dtype=np.float32)
    alpha = np.ones((4, 4), dtype=np.float32)
    fg, bg = compute_initial_means(image, alpha)
    np.testing.assert_allclose(fg, [0.5, 0.5, 0.5])
    np.testing.assert_allclose(bg, [0.0, 0.0, 0.0])


def test_initial_means_pure_background():
    image = np.full((4, 4, 3), 0.7, dtype=np.float32)
    alpha = np.zeros((4, 4), dtype=np.float32)
    fg, bg = compute_initial_means(image, alpha)
    np.testing.assert_allclose(fg, [0.0, 0.0, 0.0])
    np.testing.assert_allclose(bg, [0.7, 0.7, 0.7], rtol=1e-6)


def test_initial_means_mixed_and_clamped():
    rng = np.random.default_rng(42)
    image = rng.random((16, 16, 3)).astype(np.float32)
    alpha = rng.random((16, 16)).astype(np.float32)
    fg, bg = compute_initial_means(image, alpha)
    assert fg.shape == (3,) and fg.dtype == np.float32
    assert bg.shape == (3,) and bg.dtype == np.float32
    assert np.all((fg >= 0.0) & (fg <= 1.0))
    assert np.all((bg >= 0.0) & (bg <= 1.0))

    # Out-of-range image values are clamped to [0, 1] after float64 accumulation
    big_img = np.full((4, 4, 3), 2.5, dtype=np.float32)
    fg2, _ = compute_initial_means(big_img, np.ones((4, 4), dtype=np.float32))
    np.testing.assert_array_equal(fg2, np.ones(3, dtype=np.float32))


@pytest.mark.parametrize(
    ("kwargs", "match"),
    [
        ({"regularization": 0.0}, "regularization must be a finite positive value"),
        ({"regularization": -1.0}, "regularization must be a finite positive value"),
        ({"regularization": math.nan}, "regularization must be a finite positive value"),
        ({"regularization": math.inf}, "regularization must be a finite positive value"),
        ({"gradient_weight": -0.1}, "gradient_weight must be a finite non-negative value"),
        ({"gradient_weight": math.nan}, "gradient_weight must be a finite non-negative value"),
        ({"gradient_weight": math.inf}, "gradient_weight must be a finite non-negative value"),
        ({"n_small_iterations": -1}, "n_small_iterations must be non-negative"),
        ({"n_big_iterations": -1}, "n_big_iterations must be non-negative"),
        ({"small_size": 0}, "small_size must be at least 1"),
    ],
)
def test_estimator_params_validation(kwargs, match):
    with pytest.raises(ValueError, match=match):
        EstimatorParams(**kwargs)
