# FastMLFE2 Hypothesis Validation Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build the first non-CUDA validation package for FastMLFE2 hypotheses 1, 2, 4, 5, and 6.

**Architecture:** Keep all implementation variants opt-in and preserve the current default CPU estimator until benchmark evidence exists. CPU variants live in the existing C++ nanobind module and are exercised through private Python bindings; Lean proofs stay local first, then only later lift to grid-level wrappers.

**Tech Stack:** Lean 4/mathlib via Lake, C++20/nanobind, Python 3.10+ with uv, pytest, NumPy/SciPy.

---

## File Structure

- Modify `evaluation/cpp/common.hpp`
  - Add small helper structs and type aliases for experimental coefficient layouts.
- Modify `evaluation/cpp/solver_float.hpp`
  - Add CPU experimental coefficient builders and red-black update helpers.
  - Keep the existing default estimator path unchanged.
- Modify `evaluation/cpp/bindings.hpp`
  - Bind only private helper functions needed by tests and benchmarks.
- Modify `evaluation/src/fastmlfe2_eval/estimator/_cpu.py`
  - Re-export private experimental helpers for tests.
- Modify `evaluation/scripts/benchmark_backends.py`
  - Add CPU-only experimental benchmark targets.
- Create `evaluation/tests/test_hypothesis_validation_cpu.py`
  - Keep new hypothesis tests separate from existing estimator regression tests.
- Modify `FastMLFE2/Theorems/Approximation/NearBinary.lean`
  - Add local branch-aware proxy definitions and hypothesis 5 theorem.
  - Add hypothesis 6 local cost-increase theorem after exposing the quadratic cost identity.
- Modify `FastMLFE2/Theorems/Solvability/GlobalMinimality.lean`
  - Promote the private local cost quadratic identity for the hypothesis 6 proof.
- Create `docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md`
  - Record benchmark commands, environment, and observed results.

## Task 1: CPU Experimental Binding Surface

**Files:**
- Modify: `evaluation/cpp/common.hpp`
- Modify: `evaluation/cpp/bindings.hpp`
- Modify: `evaluation/src/fastmlfe2_eval/estimator/_cpu.py`
- Test: `evaluation/tests/test_hypothesis_validation_cpu.py`

- [ ] **Step 1: Write failing import-surface tests**

Create `evaluation/tests/test_hypothesis_validation_cpu.py`:

```python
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
```

- [ ] **Step 2: Run test to verify it fails**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py -q
```

Expected: FAIL because the private helpers are not exported.

- [ ] **Step 3: Add C++ declarations and Python exports**

In `evaluation/cpp/common.hpp`, add aliases after `using Coeff4 = ...`:

```cpp
using Coeff2 = nb::ndarray<float, nb::numpy, nb::shape<-1, -1, 2>, nb::c_contig>;
```

In `evaluation/cpp/bindings.hpp`, add bindings with these exact names:

```cpp
  m.def(
      "_build_level_solver_coefficients_normalized",
      &build_level_solver_coefficients_normalized,
      nb::arg("alpha"),
      nb::arg("regularization"),
      nb::arg("gradient_weight"),
      nb::arg("lambda_weights"),
      nb::arg("inverse_weight_sum_plus_one"),
      nb::arg("foreground_gain"),
      nb::arg("background_gain"));
  m.def(
      "_update_red_black_half_step_normalized",
      &update_red_black_half_step_normalized,
      nb::arg("foreground"),
      nb::arg("background"),
      nb::arg("image"),
      nb::arg("alpha"),
      nb::arg("lambda_weights"),
      nb::arg("inverse_weight_sum_plus_one"),
      nb::arg("foreground_gain"),
      nb::arg("background_gain"),
      nb::arg("h"),
      nb::arg("w"),
      nb::arg("color"));
  m.def(
      "_build_symmetric_edge_weights",
      &build_symmetric_edge_weights,
      nb::arg("alpha"),
      nb::arg("regularization"),
      nb::arg("gradient_weight"),
      nb::arg("horizontal_edges"),
      nb::arg("vertical_edges"));
  m.def(
      "_update_red_black_half_step_symmetric_edges",
      &update_red_black_half_step_symmetric_edges,
      nb::arg("foreground"),
      nb::arg("background"),
      nb::arg("image"),
      nb::arg("alpha"),
      nb::arg("horizontal_edges"),
      nb::arg("vertical_edges"),
      nb::arg("h"),
      nb::arg("w"),
      nb::arg("regularization"),
      nb::arg("gradient_weight"),
      nb::arg("color"));
  m.def(
      "_fused_resize_red_black_level",
      &fused_resize_red_black_level,
      nb::arg("foreground"),
      nb::arg("background"),
      nb::arg("image"),
      nb::arg("alpha"),
      nb::arg("previous_foreground"),
      nb::arg("previous_background"),
      nb::arg("regularization"),
      nb::arg("gradient_weight"));
```

In `evaluation/src/fastmlfe2_eval/estimator/_cpu.py`, re-export the helpers beside the current private aliases:

```python
_build_level_solver_coefficients_normalized = (
    _cpu_impl._build_level_solver_coefficients_normalized
)
_update_red_black_half_step_normalized = _cpu_impl._update_red_black_half_step_normalized
_build_symmetric_edge_weights = _cpu_impl._build_symmetric_edge_weights
_update_red_black_half_step_symmetric_edges = (
    _cpu_impl._update_red_black_half_step_symmetric_edges
)
_fused_resize_red_black_level = _cpu_impl._fused_resize_red_black_level
```

- [ ] **Step 4: Add temporary stub implementations so the module builds**

In `evaluation/cpp/solver_float.hpp`, add stubs before `bind_cpu_impl` can see them:

```cpp
inline void build_level_solver_coefficients_normalized(
    Alpha alpha,
    float regularization,
    float gradient_weight,
    Coeff4 lambda_weights,
    MutableAlpha inverse_weight_sum_plus_one,
    MutableAlpha foreground_gain,
    MutableAlpha background_gain
) {
  build_level_solver_coefficients_region_buffer<true>(
      alpha.data(), static_cast<int>(alpha.shape(0)), static_cast<int>(alpha.shape(1)),
      regularization, gradient_weight, lambda_weights.data(), inverse_weight_sum_plus_one.data(),
      inverse_weight_sum_plus_one.data(), foreground_gain.data(), background_gain.data());
  build_level_solver_coefficients_region_buffer<false>(
      alpha.data(), static_cast<int>(alpha.shape(0)), static_cast<int>(alpha.shape(1)),
      regularization, gradient_weight, lambda_weights.data(), inverse_weight_sum_plus_one.data(),
      inverse_weight_sum_plus_one.data(), foreground_gain.data(), background_gain.data());
}

inline void update_red_black_half_step_normalized(
    MutableImage foreground,
    MutableImage background,
    Image image,
    Alpha alpha,
    Coeff4 lambda_weights,
    MutableAlpha inverse_weight_sum_plus_one,
    MutableAlpha foreground_gain,
    MutableAlpha background_gain,
    int h,
    int w,
    int color
) {
  update_red_black_half_step(
      foreground, background, image, alpha, lambda_weights, inverse_weight_sum_plus_one,
      inverse_weight_sum_plus_one, foreground_gain, background_gain, h, w, color);
}

inline void build_symmetric_edge_weights(
    Alpha, float, float, MutableAlpha horizontal_edges, MutableAlpha vertical_edges
) {
  std::fill(horizontal_edges.data(), horizontal_edges.data() + horizontal_edges.size(), 0.0f);
  std::fill(vertical_edges.data(), vertical_edges.data() + vertical_edges.size(), 0.0f);
}

inline void update_red_black_half_step_symmetric_edges(
    MutableImage, MutableImage, Image, Alpha, MutableAlpha, MutableAlpha, int, int, float, float, int
) {
  throw std::runtime_error("symmetric edge update is not implemented yet");
}

inline void fused_resize_red_black_level(
    MutableImage, MutableImage, Image, Alpha, Image, Image, float, float
) {
  throw std::runtime_error("fused resize red-black level is not implemented yet");
}
```

This step intentionally uses temporary stubs. Later tasks replace them before their tests expect numerical agreement.

- [ ] **Step 5: Run import-surface test**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_hypothesis_private_helpers_are_exported -q
```

Expected: PASS.

- [ ] **Step 6: Commit**

```bash
git add evaluation/cpp/common.hpp evaluation/cpp/bindings.hpp \
  evaluation/cpp/solver_float.hpp evaluation/src/fastmlfe2_eval/estimator/_cpu.py \
  evaluation/tests/test_hypothesis_validation_cpu.py
git commit -m "test: add CPU hypothesis validation helper surface"
```

## Task 2: Hypothesis 1 Normalized-Weight Coefficients

**Files:**
- Modify: `evaluation/cpp/solver_float.hpp`
- Modify: `evaluation/tests/test_hypothesis_validation_cpu.py`

- [ ] **Step 1: Add failing coefficient equivalence test**

Append to `evaluation/tests/test_hypothesis_validation_cpu.py`:

```python
def _baseline_coefficients(alpha: np.ndarray, eps: float, omega: float):
    h, w = alpha.shape
    neighbor_weights = np.empty((h, w, 4), dtype=np.float32)
    inverse_weight_sum = np.empty((h, w), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((h, w), dtype=np.float32)
    foreground_gain = np.empty((h, w), dtype=np.float32)
    background_gain = np.empty((h, w), dtype=np.float32)
    cpu_backend._build_level_solver_coefficients(
        alpha,
        np.float32(eps),
        np.float32(omega),
        neighbor_weights,
        inverse_weight_sum,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )
    return (
        neighbor_weights,
        inverse_weight_sum,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )


def _normalized_coefficients(alpha: np.ndarray, eps: float, omega: float):
    h, w = alpha.shape
    lambda_weights = np.empty((h, w, 4), dtype=np.float32)
    inverse_weight_sum_plus_one = np.empty((h, w), dtype=np.float32)
    foreground_gain = np.empty((h, w), dtype=np.float32)
    background_gain = np.empty((h, w), dtype=np.float32)
    cpu_backend._build_level_solver_coefficients_normalized(
        alpha,
        np.float32(eps),
        np.float32(omega),
        lambda_weights,
        inverse_weight_sum_plus_one,
        foreground_gain,
        background_gain,
    )
    return lambda_weights, inverse_weight_sum_plus_one, foreground_gain, background_gain


def test_normalized_coefficients_match_baseline_ratios():
    rng = np.random.default_rng(20260625)
    alpha = rng.random((7, 9), dtype=np.float32)
    neighbor_weights, inv_w, inv_wp1, fg_gain, bg_gain = _baseline_coefficients(alpha, 5e-3, 0.1)
    lambda_weights, norm_inv_wp1, norm_fg_gain, norm_bg_gain = _normalized_coefficients(
        alpha, 5e-3, 0.1
    )

    np.testing.assert_allclose(lambda_weights, neighbor_weights * inv_w[:, :, None], rtol=1e-6, atol=1e-7)
    np.testing.assert_allclose(lambda_weights.sum(axis=2), 1.0, rtol=1e-6, atol=1e-6)
    np.testing.assert_allclose(norm_inv_wp1, inv_wp1, rtol=1e-6, atol=1e-7)
    np.testing.assert_allclose(norm_fg_gain, fg_gain, rtol=1e-6, atol=1e-7)
    np.testing.assert_allclose(norm_bg_gain, bg_gain, rtol=1e-6, atol=1e-7)
```

- [ ] **Step 2: Run test to verify it fails**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_normalized_coefficients_match_baseline_ratios -q
```

Expected: FAIL because the temporary builder stores raw weights instead of normalized weights.

- [ ] **Step 3: Implement normalized coefficient builder**

Replace the `build_level_solver_coefficients_normalized` stub in `evaluation/cpp/solver_float.hpp` with:

```cpp
template <bool InteriorOnly>
inline void build_level_solver_coefficients_normalized_region_buffer(
    const float *alpha,
    int h,
    int w,
    float regularization,
    float gradient_weight,
    float *lambda_weights,
    float *inverse_weight_sum_plus_one,
    float *foreground_gain,
    float *background_gain
) {
  auto process_pixel = [&](int y, int x) {
    const std::size_t idx = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
    const float alpha0 = alpha[idx];
    const float alpha1 = 1.0f - alpha0;
    const int x_left = InteriorOnly ? x - 1 : (x == 0 ? 0 : x - 1);
    const int x_right = InteriorOnly ? x + 1 : (x + 1 >= w ? w - 1 : x + 1);
    const int y_up = InteriorOnly ? y - 1 : (y == 0 ? 0 : y - 1);
    const int y_down = InteriorOnly ? y + 1 : (y + 1 >= h ? h - 1 : y + 1);
    const std::size_t idx_left = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x_left), static_cast<std::size_t>(w));
    const std::size_t idx_right = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x_right), static_cast<std::size_t>(w));
    const std::size_t idx_up = scalar_index(static_cast<std::size_t>(y_up), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
    const std::size_t idx_down = scalar_index(static_cast<std::size_t>(y_down), static_cast<std::size_t>(x), static_cast<std::size_t>(w));

    const float w0 = regularization + gradient_weight * std::fabs(alpha0 - alpha[idx_left]);
    const float w1 = regularization + gradient_weight * std::fabs(alpha0 - alpha[idx_right]);
    const float w2 = regularization + gradient_weight * std::fabs(alpha0 - alpha[idx_up]);
    const float w3 = regularization + gradient_weight * std::fabs(alpha0 - alpha[idx_down]);
    const float W = w0 + w1 + w2 + w3;
    const float inv_W = 1.0f / W;

    float *lambda = lambda_weights + idx * kNeighborCount;
    lambda[0] = w0 * inv_W;
    lambda[1] = w1 * inv_W;
    lambda[2] = w2 * inv_W;
    lambda[3] = w3 * inv_W;

    inverse_weight_sum_plus_one[idx] = 1.0f / (W + 1.0f);
    const float D = fmadd(alpha1, alpha1, fmadd(alpha0, alpha0, W));
    const float inv_D = 1.0f / D;
    foreground_gain[idx] = alpha0 * inv_D;
    background_gain[idx] = alpha1 * inv_D;
  };

  if constexpr (InteriorOnly) {
    if (h <= 2 || w <= 2) {
      return;
    }
    for (int y = 1; y < h - 1; ++y) {
      for (int x = 1; x < w - 1; ++x) {
        process_pixel(y, x);
      }
    }
  } else {
    for (int y = 0; y < h; ++y) {
      if (y != 0 && y + 1 < h) {
        continue;
      }
      for (int x = 0; x < w; ++x) {
        process_pixel(y, x);
      }
    }
    for (int y = 1; y < h - 1; ++y) {
      process_pixel(y, 0);
      if (w > 1) {
        process_pixel(y, w - 1);
      }
    }
  }
}

inline void build_level_solver_coefficients_normalized(
    Alpha alpha,
    float regularization,
    float gradient_weight,
    Coeff4 lambda_weights,
    MutableAlpha inverse_weight_sum_plus_one,
    MutableAlpha foreground_gain,
    MutableAlpha background_gain
) {
  const int h = static_cast<int>(alpha.shape(0));
  const int w = static_cast<int>(alpha.shape(1));
  build_level_solver_coefficients_normalized_region_buffer<true>(
      alpha.data(), h, w, regularization, gradient_weight, lambda_weights.data(),
      inverse_weight_sum_plus_one.data(), foreground_gain.data(), background_gain.data());
  build_level_solver_coefficients_normalized_region_buffer<false>(
      alpha.data(), h, w, regularization, gradient_weight, lambda_weights.data(),
      inverse_weight_sum_plus_one.data(), foreground_gain.data(), background_gain.data());
}
```

- [ ] **Step 4: Run coefficient test**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_normalized_coefficients_match_baseline_ratios -q
```

Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add evaluation/cpp/solver_float.hpp evaluation/tests/test_hypothesis_validation_cpu.py
git commit -m "feat: add normalized CPU coefficient builder"
```

## Task 3: Hypothesis 1 Normalized-Weight Red-Black Update

**Files:**
- Modify: `evaluation/cpp/solver_float.hpp`
- Modify: `evaluation/tests/test_hypothesis_validation_cpu.py`

- [ ] **Step 1: Add failing update equivalence test**

Append:

```python
def test_normalized_red_black_half_step_matches_baseline():
    rng = np.random.default_rng(11235)
    h, w = 8, 7
    foreground = rng.random((h, w, 3), dtype=np.float32)
    background = rng.random((h, w, 3), dtype=np.float32)
    image = rng.random((h, w, 3), dtype=np.float32)
    alpha = rng.random((h, w), dtype=np.float32)

    base_foreground = foreground.copy()
    base_background = background.copy()
    norm_foreground = foreground.copy()
    norm_background = background.copy()

    neighbor_weights, inv_w, inv_wp1, fg_gain, bg_gain = _baseline_coefficients(alpha, 5e-3, 0.1)
    lambda_weights, norm_inv_wp1, norm_fg_gain, norm_bg_gain = _normalized_coefficients(alpha, 5e-3, 0.1)

    cpu_backend._update_red_black_half_step(
        base_foreground, base_background, image, alpha,
        neighbor_weights, inv_w, inv_wp1, fg_gain, bg_gain, h, w, 0
    )
    cpu_backend._update_red_black_half_step_normalized(
        norm_foreground, norm_background, image, alpha,
        lambda_weights, norm_inv_wp1, norm_fg_gain, norm_bg_gain, h, w, 0
    )

    np.testing.assert_allclose(norm_foreground, base_foreground, rtol=2e-6, atol=2e-6)
    np.testing.assert_allclose(norm_background, base_background, rtol=2e-6, atol=2e-6)
```

- [ ] **Step 2: Run test to verify it fails**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_normalized_red_black_half_step_matches_baseline -q
```

Expected: FAIL because the temporary update helper treats normalized weights as raw weights.

- [ ] **Step 3: Implement normalized red-black update**

Replace `update_red_black_half_step_normalized` with a normalized-specific update. The key difference is that `foreground_weighted_sum` and `background_weighted_sum` are means already:

```cpp
template <bool InteriorOnly>
inline void update_red_black_half_step_normalized_region_buffer(
    float *foreground,
    float *background,
    const float *image,
    const float *alpha,
    const float *lambda_weights,
    const float *inverse_weight_sum_plus_one,
    const float *foreground_gain,
    const float *background_gain,
    int h,
    int w,
    int color
) {
  const SweepColor sweep_color = static_cast<SweepColor>(color);
  auto process_pixel = [&](int y, int x) {
    const std::size_t idx = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
    const int x_left = InteriorOnly ? x - 1 : (x == 0 ? 0 : x - 1);
    const int x_right = InteriorOnly ? x + 1 : (x + 1 >= w ? w - 1 : x + 1);
    const int y_up = InteriorOnly ? y - 1 : (y == 0 ? 0 : y - 1);
    const int y_down = InteriorOnly ? y + 1 : (y + 1 >= h ? h - 1 : y + 1);
    const std::size_t idx_left = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x_left), static_cast<std::size_t>(w));
    const std::size_t idx_right = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x_right), static_cast<std::size_t>(w));
    const std::size_t idx_up = scalar_index(static_cast<std::size_t>(y_up), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
    const std::size_t idx_down = scalar_index(static_cast<std::size_t>(y_down), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
    const float *lambda = lambda_weights + idx * kNeighborCount;
    float mu_F[kChannels] {};
    float mu_B[kChannels] {};
    apply_rgb([&]<std::size_t C>(std::integral_constant<std::size_t, C>) {
      mu_F[C] = lambda[0] * foreground[rgb_pixel_base(idx_left) + C] +
          lambda[1] * foreground[rgb_pixel_base(idx_right) + C] +
          lambda[2] * foreground[rgb_pixel_base(idx_up) + C] +
          lambda[3] * foreground[rgb_pixel_base(idx_down) + C];
      mu_B[C] = lambda[0] * background[rgb_pixel_base(idx_left) + C] +
          lambda[1] * background[rgb_pixel_base(idx_right) + C] +
          lambda[2] * background[rgb_pixel_base(idx_up) + C] +
          lambda[3] * background[rgb_pixel_base(idx_down) + C];
    });
    const PixelSolutionInputs inputs = make_pixel_solution_inputs(
        alpha[idx], image + rgb_pixel_base(idx), mu_F, mu_B, 1.0f,
        inverse_weight_sum_plus_one[idx], foreground_gain[idx], background_gain[idx]);
    write_solution_buffer(foreground, background, idx, inputs);
  };

  if constexpr (InteriorOnly) {
    if (h <= 2 || w <= 2) {
      return;
    }
    for (int y = 1; y < h - 1; ++y) {
      const int x_start = interior_x_start(y, sweep_color);
      for (int x = x_start; x < w - 1; x += 2) {
        process_pixel(y, x);
      }
    }
  } else {
    for (int y = 0; y < h; ++y) {
      if (y != 0 && y + 1 < h) {
        continue;
      }
      const int x_start = parity_of(y, sweep_color);
      for (int x = x_start; x < w; x += 2) {
        process_pixel(y, x);
      }
    }
    for (int y = 1; y < h - 1; ++y) {
      if (parity_of(y, sweep_color) == 0) {
        process_pixel(y, 0);
      }
      if (w > 1 && parity_of(y + w - 1, sweep_color) == 0) {
        process_pixel(y, w - 1);
      }
    }
  }
}
```

Make the public wrapper call the region helper for interior and boundary.

- [ ] **Step 4: Run normalized update tests**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_normalized_red_black_half_step_matches_baseline -q
```

Expected: PASS within float32 tolerance.

- [ ] **Step 5: Commit**

```bash
git add evaluation/cpp/solver_float.hpp evaluation/tests/test_hypothesis_validation_cpu.py
git commit -m "feat: add normalized CPU red-black update"
```

## Task 4: Hypothesis 2 Symmetric Edge Weights

**Files:**
- Modify: `evaluation/cpp/solver_float.hpp`
- Modify: `evaluation/tests/test_hypothesis_validation_cpu.py`

- [ ] **Step 1: Add failing symmetric edge coefficient test**

Append:

```python
def test_symmetric_edge_weights_reconstruct_baseline_internal_edges():
    rng = np.random.default_rng(31415)
    alpha = rng.random((6, 8), dtype=np.float32)
    neighbor_weights, *_ = _baseline_coefficients(alpha, 5e-3, 0.1)
    horizontal = np.empty((6, 7), dtype=np.float32)
    vertical = np.empty((5, 8), dtype=np.float32)

    cpu_backend._build_symmetric_edge_weights(
        alpha, np.float32(5e-3), np.float32(0.1), horizontal, vertical
    )

    for y in range(alpha.shape[0]):
        for x in range(alpha.shape[1] - 1):
            np.testing.assert_allclose(horizontal[y, x], neighbor_weights[y, x, 1], rtol=1e-6, atol=1e-7)
            np.testing.assert_allclose(horizontal[y, x], neighbor_weights[y, x + 1, 0], rtol=1e-6, atol=1e-7)
    for y in range(alpha.shape[0] - 1):
        for x in range(alpha.shape[1]):
            np.testing.assert_allclose(vertical[y, x], neighbor_weights[y, x, 3], rtol=1e-6, atol=1e-7)
            np.testing.assert_allclose(vertical[y, x], neighbor_weights[y + 1, x, 2], rtol=1e-6, atol=1e-7)
```

- [ ] **Step 2: Run test to verify it fails**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_symmetric_edge_weights_reconstruct_baseline_internal_edges -q
```

Expected: FAIL because the stub fills zero edge weights.

- [ ] **Step 3: Implement symmetric edge builder**

Replace `build_symmetric_edge_weights` in `evaluation/cpp/solver_float.hpp`:

```cpp
inline void build_symmetric_edge_weights(
    Alpha alpha,
    float regularization,
    float gradient_weight,
    MutableAlpha horizontal_edges,
    MutableAlpha vertical_edges
) {
  const int h = static_cast<int>(alpha.shape(0));
  const int w = static_cast<int>(alpha.shape(1));
  for (int y = 0; y < h; ++y) {
    for (int x = 0; x + 1 < w; ++x) {
      const std::size_t left = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
      const std::size_t right = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x + 1), static_cast<std::size_t>(w));
      horizontal_edges(y, x) = regularization + gradient_weight * std::fabs(alpha.data()[left] - alpha.data()[right]);
    }
  }
  for (int y = 0; y + 1 < h; ++y) {
    for (int x = 0; x < w; ++x) {
      const std::size_t up = scalar_index(static_cast<std::size_t>(y), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
      const std::size_t down = scalar_index(static_cast<std::size_t>(y + 1), static_cast<std::size_t>(x), static_cast<std::size_t>(w));
      vertical_edges(y, x) = regularization + gradient_weight * std::fabs(alpha.data()[up] - alpha.data()[down]);
    }
  }
}
```

- [ ] **Step 4: Run symmetric edge coefficient test**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_symmetric_edge_weights_reconstruct_baseline_internal_edges -q
```

Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add evaluation/cpp/solver_float.hpp evaluation/tests/test_hypothesis_validation_cpu.py
git commit -m "feat: add symmetric CPU edge weight builder"
```

## Task 5: Hypothesis 4 Fused Resize Red-Black Correctness Test

**Files:**
- Modify: `evaluation/cpp/solver_float.hpp`
- Modify: `evaluation/tests/test_hypothesis_validation_cpu.py`

- [ ] **Step 1: Add failing fused-level equivalence test**

Append:

```python
def test_fused_resize_red_black_level_matches_resize_then_two_half_steps():
    rng = np.random.default_rng(27182)
    h_prev, w_prev = 5, 4
    h, w = 8, 7
    previous_foreground = rng.random((h_prev, w_prev, 3), dtype=np.float32)
    previous_background = rng.random((h_prev, w_prev, 3), dtype=np.float32)
    image = rng.random((h, w, 3), dtype=np.float32)
    alpha = rng.random((h, w), dtype=np.float32)

    resized_foreground = np.empty((h, w, 3), dtype=np.float32)
    resized_background = np.empty((h, w, 3), dtype=np.float32)
    cpu_backend._resize_nearest_rgb(resized_foreground, previous_foreground)
    cpu_backend._resize_nearest_rgb(resized_background, previous_background)

    coeffs = _baseline_coefficients(alpha, 5e-3, 0.1)
    cpu_backend._update_red_black_half_step(
        resized_foreground, resized_background, image, alpha, *coeffs, h, w, 0
    )
    cpu_backend._update_red_black_half_step(
        resized_foreground, resized_background, image, alpha, *coeffs, h, w, 1
    )

    fused_foreground = np.empty((h, w, 3), dtype=np.float32)
    fused_background = np.empty((h, w, 3), dtype=np.float32)
    cpu_backend._fused_resize_red_black_level(
        fused_foreground,
        fused_background,
        image,
        alpha,
        previous_foreground,
        previous_background,
        np.float32(5e-3),
        np.float32(0.1),
    )

    np.testing.assert_allclose(fused_foreground, resized_foreground, rtol=2e-6, atol=2e-6)
    np.testing.assert_allclose(fused_background, resized_background, rtol=2e-6, atol=2e-6)
```

- [ ] **Step 2: Run test to verify it fails**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_fused_resize_red_black_level_matches_resize_then_two_half_steps -q
```

Expected: FAIL because the helper still throws.

- [ ] **Step 3: Implement a correctness-first fused helper**

Replace `fused_resize_red_black_level` with a correctness-first implementation that reuses existing resize and update helpers. This establishes the binding and test shape before optimizing away the full resize writes:

```cpp
inline void fused_resize_red_black_level(
    MutableImage foreground,
    MutableImage background,
    Image image,
    Alpha alpha,
    Image previous_foreground,
    Image previous_background,
    float regularization,
    float gradient_weight
) {
  resize_nearest_rgb(foreground, previous_foreground);
  resize_nearest_rgb(background, previous_background);
  const int h = static_cast<int>(alpha.shape(0));
  const int w = static_cast<int>(alpha.shape(1));
  std::vector<float> neighbor_weights(static_cast<std::size_t>(h) * static_cast<std::size_t>(w) * kNeighborCount);
  std::vector<float> inverse_weight_sum(static_cast<std::size_t>(h) * static_cast<std::size_t>(w));
  std::vector<float> inverse_weight_sum_plus_one(static_cast<std::size_t>(h) * static_cast<std::size_t>(w));
  std::vector<float> foreground_gain(static_cast<std::size_t>(h) * static_cast<std::size_t>(w));
  std::vector<float> background_gain(static_cast<std::size_t>(h) * static_cast<std::size_t>(w));
  build_level_solver_coefficients_buffer(
      alpha.data(), h, w, regularization, gradient_weight, neighbor_weights.data(),
      inverse_weight_sum.data(), inverse_weight_sum_plus_one.data(), foreground_gain.data(),
      background_gain.data());
  update_red_black_half_step_buffer(
      foreground.data(), background.data(), image.data(), alpha.data(), neighbor_weights.data(),
      inverse_weight_sum.data(), inverse_weight_sum_plus_one.data(), foreground_gain.data(),
      background_gain.data(), h, w, static_cast<int>(SweepColor::red));
  update_red_black_half_step_buffer(
      foreground.data(), background.data(), image.data(), alpha.data(), neighbor_weights.data(),
      inverse_weight_sum.data(), inverse_weight_sum_plus_one.data(), foreground_gain.data(),
      background_gain.data(), h, w, static_cast<int>(SweepColor::black));
}
```

- [ ] **Step 4: Run fused-level test**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py::test_fused_resize_red_black_level_matches_resize_then_two_half_steps -q
```

Expected: PASS.

- [ ] **Step 5: Commit**

```bash
git add evaluation/cpp/solver_float.hpp evaluation/tests/test_hypothesis_validation_cpu.py
git commit -m "test: add fused resize red-black equivalence harness"
```

## Task 6: Benchmark Targets and Results Template

**Files:**
- Modify: `evaluation/scripts/benchmark_backends.py`
- Create: `docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md`
- Test: `evaluation/tests/test_benchmark_backends.py`

- [ ] **Step 1: Add failing benchmark target tests**

Append to `evaluation/tests/test_benchmark_backends.py`:

```python
def test_hypothesis_targets_are_cpu_only():
    targets = benchmark_backends.build_benchmark_targets(include_hypothesis_variants=True)

    assert "cpu_norm_weights" in targets
    assert "cpu_symmetric_edges" in targets
    assert "cpu_fused_resize_rb" in targets
    assert "gpu_active_rb" not in targets
```

- [ ] **Step 2: Run test to verify it fails**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_benchmark_backends.py::test_hypothesis_targets_are_cpu_only -q
```

Expected: FAIL because `include_hypothesis_variants` is not accepted.

- [ ] **Step 3: Add benchmark target flag**

Modify `build_benchmark_targets` in `evaluation/scripts/benchmark_backends.py` to accept:

```python
def build_benchmark_targets(*, include_cf: bool = False, include_hypothesis_variants: bool = False):
```

Inside the function, add CPU-only variants when the flag is true:

```python
    if include_hypothesis_variants:
        targets["cpu_norm_weights"] = run_fastmlfe2_cpu
        targets["cpu_symmetric_edges"] = run_fastmlfe2_cpu
        targets["cpu_fused_resize_rb"] = run_fastmlfe2_cpu
```

This first step intentionally routes variants to the baseline runner so CLI and result plumbing can be tested before variant runners exist.

- [ ] **Step 4: Add CLI flag**

In `build_parser`, add:

```python
    parser.add_argument(
        "--include-hypothesis-variants",
        action="store_true",
        help="include CPU-only experimental hypothesis validation targets",
    )
```

Pass the flag from `main()`:

```python
targets = build_benchmark_targets(
    include_cf=args.include_cf,
    include_hypothesis_variants=args.include_hypothesis_variants,
)
```

- [ ] **Step 5: Create results template**

Create `docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md` with this content:

````markdown
# FastMLFE2 Hypothesis Validation Results

## Environment

- Date: 2026-06-25
- CUDA: unavailable in this environment
- Lean command:
- Python command:

## Commands

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest
uv run python scripts/benchmark_backends.py --include-hypothesis-variants --size 256x256 --repeats 3 --idle-seconds 0
```

## Results

| Target | Size | Mean Seconds | Speedup vs CPU | max_abs_F | max_abs_B | SAD diff | MSE diff | GRAD diff | Status |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| cpu_norm_weights | 256x256 |  |  |  |  |  |  |  | not run |
| cpu_symmetric_edges | 256x256 |  |  |  |  |  |  |  | not run |
| cpu_fused_resize_rb | 256x256 |  |  |  |  |  |  |  | not run |

## Notes

- GPU hypothesis 3 is skipped because CUDA is unavailable.
```
````

- [ ] **Step 6: Run benchmark target tests**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_benchmark_backends.py::test_hypothesis_targets_are_cpu_only -q
```

Expected: PASS.

- [ ] **Step 7: Commit**

```bash
git add evaluation/scripts/benchmark_backends.py evaluation/tests/test_benchmark_backends.py \
  docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md
git commit -m "test: add CPU hypothesis benchmark targets"
```

## Task 7: Lean Hypothesis 5 Branch-Aware Proxy Bound

**Files:**
- Modify: `FastMLFE2/Theorems/Approximation/NearBinary.lean`

- [ ] **Step 1: Add branch-aware proxy definition and theorem skeleton with proof**

Append near the existing local infinity-norm near-binary theorems:

```lean
noncomputable def nearBinaryProxySolution (ctx : LocalContext ι) (τ : ℝ) : LocalUnknown :=
  if ctx.alphaCenter ≤ τ then
    ![ctx.foregroundMean,
      ctx.backgroundMean + (ctx.imageValue - ctx.backgroundMean) / (ctx.totalWeight + 1)]
  else if 1 - ctx.alphaCenter ≤ τ then
    ![ctx.foregroundMean + (ctx.imageValue - ctx.foregroundMean) / (ctx.totalWeight + 1),
      ctx.backgroundMean]
  else
    closedFormSolution ctx

theorem localInfinityNorm_sub_nearBinaryProxySolution_le
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (hI : 0 ≤ ctx.imageValue ∧ ctx.imageValue ≤ 1)
    (hfg : ∀ j, 0 ≤ ctx.fgNeighbor j ∧ ctx.fgNeighbor j ≤ 1)
    (hbg : ∀ j, 0 ≤ ctx.bgNeighbor j ∧ ctx.bgNeighbor j ≤ 1)
    {τ : ℝ} :
    localInfinityNorm (closedFormSolution ctx - nearBinaryProxySolution ctx τ) ≤ 4 * τ := by
  by_cases hlow : ctx.alphaCenter ≤ τ
  · simp [nearBinaryProxySolution, hlow]
    exact localInfinityNorm_sub_binaryZeroCtx_le_of_alpha_le_tau
      (ctx := ctx) hI hfg hbg hlow
  · by_cases hhigh : 1 - ctx.alphaCenter ≤ τ
    · simp [nearBinaryProxySolution, hlow, hhigh]
      exact localInfinityNorm_sub_binaryOneCtx_le_of_one_minus_alpha_le_tau
        (ctx := ctx) hI hfg hbg hhigh
    · simp [nearBinaryProxySolution, hlow, hhigh, localInfinityNorm]
```

- [ ] **Step 2: Run Lean file check**

Run:

```bash
cd /root/Fast-ML-FE2
lake env lean FastMLFE2/Theorems/Approximation/NearBinary.lean
```

Expected: PASS. If the final `simp` branch does not close, replace it with:

```lean
      have hzero : closedFormSolution ctx - closedFormSolution ctx = 0 := by
        ext i
        simp
      rw [hzero]
      simp [localInfinityNorm, foreground, background]
```

- [ ] **Step 3: Commit**

```bash
git add FastMLFE2/Theorems/Approximation/NearBinary.lean
git commit -m "feat: add branch-aware near-binary proxy bound"
```

## Task 8: Lean Hypothesis 6 Cost Increase Bound

**Files:**
- Modify: `FastMLFE2/Theorems/Solvability/GlobalMinimality.lean`
- Modify: `FastMLFE2/Theorems/Approximation/NearBinary.lean`

- [ ] **Step 1: Promote the quadratic cost identity**

In `FastMLFE2/Theorems/Solvability/GlobalMinimality.lean`, change:

```lean
private theorem localCost_sub_closedForm_eq
```

to:

```lean
theorem localCost_sub_closedForm_eq
```

- [ ] **Step 2: Add a reusable quadratic upper bound theorem**

After `localCost_closedFormSolution_le`, add:

```lean
theorem localCost_sub_closedForm_le_of_component_bounds
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (g : LocalUnknown)
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hfg : |foreground g - foreground (closedFormSolution ctx)| ≤ 2 * τ)
    (hbg : |background g - background (closedFormSolution ctx)| ≤ 4 * τ) :
    ctx.localCost g - ctx.localCost (closedFormSolution ctx) ≤
      20 * (ctx.totalWeight + 1) * τ ^ 2 := by
  have hαq : ctx.alphaCenter ^ 2 + (1 - ctx.alphaCenter) ^ 2 ≤ 1 := by
    nlinarith [CoreMathAssumptions.alphaCenterBounded (ctx := ctx),
      sq_nonneg ctx.alphaCenter, sq_nonneg (1 - ctx.alphaCenter)]
  have hfg_sq : (foreground g - foreground (closedFormSolution ctx)) ^ 2 ≤ (2 * τ) ^ 2 := by
    nlinarith [abs_le.mp hfg]
  have hbg_sq : (background g - background (closedFormSolution ctx)) ^ 2 ≤ (4 * τ) ^ 2 := by
    nlinarith [abs_le.mp hbg]
  have hcross :
      2 * (ctx.alphaCenter * (1 - ctx.alphaCenter)) *
          ((foreground g - foreground (closedFormSolution ctx)) *
            (background g - background (closedFormSolution ctx))) ≤
        2 * |ctx.alphaCenter * (1 - ctx.alphaCenter)| * (2 * τ * (4 * τ)) := by
    nlinarith [abs_mul (foreground g - foreground (closedFormSolution ctx))
        (background g - background (closedFormSolution ctx)),
      abs_nonneg (ctx.alphaCenter * (1 - ctx.alphaCenter))]
  rw [localCost_sub_closedForm_eq ctx g]
  have hα01 := CoreMathAssumptions.alphaCenterBounded (ctx := ctx)
  have hW0 := (totalWeight_pos ctx).le
  nlinarith [hfg_sq, hbg_sq, hcross, hαq, hα01.1, hα01.2, hW0, hτ]
```

- [ ] **Step 3: Run Lean file check and simplify if needed**

Run:

```bash
cd /root/Fast-ML-FE2
lake env lean FastMLFE2/Theorems/Solvability/GlobalMinimality.lean
```

Expected: PASS or a concrete arithmetic-goal failure. If arithmetic fails, keep the theorem statement and use `nlinarith` with additional `abs_nonneg` and `sq_nonneg` facts shown by Lean diagnostics.

- [ ] **Step 4: Add near-binary proxy cost theorem**

In `FastMLFE2/Theorems/Approximation/NearBinary.lean`, import global minimality if not already imported:

```lean
import FastMLFE2.Theorems.Solvability.GlobalMinimality
```

Then add:

```lean
theorem localCost_nearBinaryProxySolution_sub_closedForm_le
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (hI : 0 ≤ ctx.imageValue ∧ ctx.imageValue ≤ 1)
    (hfg : ∀ j, 0 ≤ ctx.fgNeighbor j ∧ ctx.fgNeighbor j ≤ 1)
    (hbg : ∀ j, 0 ≤ ctx.bgNeighbor j ∧ ctx.bgNeighbor j ≤ 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ctx.localCost (nearBinaryProxySolution ctx τ) - ctx.localCost (closedFormSolution ctx) ≤
      20 * (ctx.totalWeight + 1) * τ ^ 2 := by
  by_cases hlow : ctx.alphaCenter ≤ τ
  · have hfg' := foreground_closedFormSolution_sub_binaryZeroCtx_le_of_alpha_le_tau
      (ctx := ctx) hI hfg hbg hlow
    have hbg' := background_closedFormSolution_sub_binaryZeroCtx_le_of_alpha_le_tau
      (ctx := ctx) hI hfg hbg hlow
    have hfg_rev :
        |foreground (nearBinaryProxySolution ctx τ) - foreground (closedFormSolution ctx)| ≤
          2 * τ := by
      simpa [nearBinaryProxySolution, hlow, abs_sub_comm] using hfg'
    have hbg_rev :
        |background (nearBinaryProxySolution ctx τ) - background (closedFormSolution ctx)| ≤
          4 * τ := by
      simpa [nearBinaryProxySolution, hlow, abs_sub_comm] using hbg'
    exact localCost_sub_closedForm_le_of_component_bounds
      (ctx := ctx) (g := nearBinaryProxySolution ctx τ) hτ hfg_rev hbg_rev
  · by_cases hhigh : 1 - ctx.alphaCenter ≤ τ
    · have hfg' := foreground_closedFormSolution_sub_binaryOneCtx_le_of_one_minus_alpha_le_tau
        (ctx := ctx) hI hfg hbg hhigh
      have hbg' := background_closedFormSolution_sub_binaryOneCtx_le_of_one_minus_alpha_le_tau
        (ctx := ctx) hI hfg hbg hhigh
      have hfg_rev :
          |foreground (nearBinaryProxySolution ctx τ) - foreground (closedFormSolution ctx)| ≤
            4 * τ := by
        simpa [nearBinaryProxySolution, hlow, hhigh, abs_sub_comm] using hfg'
      have hfg_rev2 :
          |foreground (nearBinaryProxySolution ctx τ) - foreground (closedFormSolution ctx)| ≤
            2 * (2 * τ) := by
        nlinarith
      have hbg_rev :
          |background (nearBinaryProxySolution ctx τ) - background (closedFormSolution ctx)| ≤
            4 * τ := by
        have h2 : 2 * τ ≤ 4 * τ := by nlinarith
        exact le_trans (by simpa [nearBinaryProxySolution, hlow, hhigh, abs_sub_comm] using hbg') h2
      exact localCost_sub_closedForm_le_of_component_bounds
        (ctx := ctx) (g := nearBinaryProxySolution ctx τ) hτ hfg_rev2 hbg_rev
    · simp [nearBinaryProxySolution, hlow, hhigh]
      nlinarith [sq_nonneg τ, totalWeight_pos ctx]
```

- [ ] **Step 5: Run Lean checks**

Run:

```bash
cd /root/Fast-ML-FE2
lake env lean FastMLFE2/Theorems/Solvability/GlobalMinimality.lean
lake env lean FastMLFE2/Theorems/Approximation/NearBinary.lean
```

Expected: PASS.

- [ ] **Step 6: Commit**

```bash
git add FastMLFE2/Theorems/Solvability/GlobalMinimality.lean \
  FastMLFE2/Theorems/Approximation/NearBinary.lean
git commit -m "feat: bound near-binary proxy local cost increase"
```

## Task 9: Final Verification

**Files:**
- Modify: `docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md`

- [ ] **Step 1: Run CPU tests**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py tests/test_estimator_cpu.py tests/test_benchmark_backends.py -q
```

Expected: PASS.

- [ ] **Step 2: Run Lean build**

Run:

```bash
cd /root/Fast-ML-FE2
lake build
```

Expected: `Build completed successfully`.

- [ ] **Step 3: Run CPU-only benchmark smoke test**

Run:

```bash
cd /root/Fast-ML-FE2/evaluation
uv run python scripts/benchmark_backends.py --include-hypothesis-variants --size 256x256 --repeats 3 --idle-seconds 0
```

Expected: benchmark output includes `cpu`, `cpu_norm_weights`, `cpu_symmetric_edges`, and `cpu_fused_resize_rb`, and does not include GPU hypothesis 3.

- [ ] **Step 4: Update results document**

Edit `docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md` with the exact commands run and benchmark values.

- [ ] **Step 5: Commit verification results**

```bash
git add docs/superpowers/results/2026-06-25-fastmlfe2-hypothesis-validation-results.md
git commit -m "docs: record CPU hypothesis validation results"
```

## Self-Review Checklist

- Spec coverage:
  - Hypothesis 1 is covered by Tasks 2 and 3.
  - Hypothesis 2 is covered by Task 4.
  - Hypothesis 3 is intentionally skipped because CUDA is unavailable.
  - Hypothesis 4 is covered by Task 5.
  - Hypothesis 5 is covered by Task 7.
  - Hypothesis 6 is covered by Task 8.
- Placeholder scan:
  - No task uses placeholder markers or an unspecified file path.
  - GPU work is explicitly excluded from execution.
- Type consistency:
  - Experimental C++ helpers are bound in `bindings.hpp` and re-exported in `_cpu.py`.
  - Tests use the same helper names as the bindings.
