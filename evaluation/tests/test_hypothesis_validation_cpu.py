from __future__ import annotations

import numpy as np

from fastmlfe2_eval.estimator import _cpu as cpu_backend


def test_hypothesis_private_helpers_are_exported():
    assert hasattr(cpu_backend, "_build_level_solver_coefficients_normalized")
    assert hasattr(cpu_backend, "_update_red_black_half_step_normalized")
    assert hasattr(cpu_backend, "_build_symmetric_edge_weights")
    assert hasattr(cpu_backend, "_update_red_black_half_step_symmetric_edges")
    assert hasattr(cpu_backend, "_fused_resize_red_black_level")


def test_experimental_helpers_accept_float32_arrays():
    alpha = np.full((3, 3), 0.5, dtype=np.float32)
    lambda_weights = np.empty((3, 3, 4), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((3, 3), dtype=np.float32)
    foreground_gain = np.empty((3, 3), dtype=np.float32)
    background_gain = np.empty((3, 3), dtype=np.float32)

    cpu_backend._build_level_solver_coefficients_normalized(
        alpha,
        np.float32(0.1),
        np.float32(0.0),
        lambda_weights,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )

    np.testing.assert_allclose(lambda_weights.sum(axis=2), 1.0, atol=1e-6)
