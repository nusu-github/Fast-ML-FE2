# Fast-ML-FE2 Evaluation

Certified C++20 / CUDA / Python implementation and evaluation harness corresponding to the
**Fast-ML-FE2** Lean 4 formalization ([`FastMLFE2/IEEE754/SafeSolver.lean`](../FastMLFE2/IEEE754/SafeSolver.lean)).

## Highlights

- **Exact IEEE 754 Algorithm Parity**: C++20 (`float32` & `float64` templates in
  [`cpp/solver.hpp`](cpp/solver.hpp)) and CUDA (`float32` kernel in
  [`src/fastmlfe2_eval/estimator/_gpu.py`](src/fastmlfe2_eval/estimator/_gpu.py) with
  `--fmad=false`) implement the Lean-verified **max-scaled signed-ratio 3-lerp tree + factored
  residual + dual-regime Sherman-Morrison** Red-Black Gauss-Seidel multilevel solver.
- **Zero Overflow / Underflow / NaN Across All Finite Ranges**: Tested from
  $\varepsilon_r = 10^{-45}$ (float32 `FLT_TRUE_MIN`) up to $\varepsilon_r = 10^{38}$ (`FLT_MAX`),
  including mixed subnormal-$\varepsilon_r$ / normal-$\omega$ regimes and `±DBL_MAX` initial means.
- **High-Performance CPU Engine**: Per-thread RAII FTZ/DAZ strictly around sweeps (never around
  coefficient construction), 128-bit SSE/FMA RGB interior sweep kernel, and deterministic OpenMP
  parallelization (bit-for-bit identical across thread counts).
- **Matting Metrics & Synthetic Families**: Overflow-safe separable 1D Gaussian gradient (`GRAD`
  with default $\sigma = 1.4$), `SAD`, `MSE`, and four deterministic synthetic test families
  (`saturating_slab`, `centered_vertical_step`, `shifted_vertical_step_pair`, `checkerboard`).

Originally derived from
[pymatting/foreground-estimation-evaluation](https://github.com/pymatting/foreground-estimation-evaluation).

## Setup & Verification

```bash
uv sync
uv run ruff check .
uv run pytest -v
```

GPU tests in `tests/test_estimator_gpu.py` skip automatically when no CUDA runtime is available.

## Quick Usage

```python
from fastmlfe2_eval import (
    estimate_fb_ml,
    gradient_error,
    list_pattern_families,
    make_pattern_case,
    mse_error,
    sad_error,
)

case = make_pattern_case("centered_vertical_step", 128, 128)
fg, bg = estimate_fb_ml(case.probe_fg, case.weights, backend="cpu")  # or "cpu_f64", "gpu"
grad = gradient_error(fg, case.reference_fg, case.weights, case.mask)
families = list_pattern_families()
```

## Benchmarks & IEEE 754 Stress Harness

```bash
# Throughput + accuracy vs float64 and PyMatting + full IEEE 754 pathology stress matrix
uv run python scripts/benchmark_backends.py --fp-stress --size 512x512 --repeats 5 --idle-seconds 0
```

## References

- Thomas Germer, Tobias Uelwer, Stefan Conrad, Stefan Harmeling.
  *Fast Multi-Level Foreground Estimation.* ICPR 2020 ([arXiv:2006.14970](https://arxiv.org/abs/2006.14970)).
- Christoph Rhemann, Carsten Rother, Jue Wang, Margrit Gelautz, Pushmeet Kohli, Pamela Rott.
  *A Perceptually Motivated Online Benchmark for Image Matting.* CVPR 2009.
