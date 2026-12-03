# Fast-ML-FE2

A compact **Lean 4** formalization and certified **IEEE 754 C++20 / CUDA** implementation of
Germer et al.'s [Fast Multi-Level Foreground Estimation](https://arxiv.org/abs/2006.14970)
(ICPR 2020).

Instead of treating floating-point execution as an afterthought, **Fast-ML-FE2** pairs a
6-module exact real theory with a 3-module **IEEE 754 floating-point verification pillar** that
formally proves why naive $2 \times 2$ Cramer implementations fail (overflow, determinant
absorption, subnormal blowup, convex-hull overshoot, constant-field drift) and certifies the
overflow-free, uniform-in-$\varepsilon_r$ $O(u)$ solver executed by C++20 and CUDA.

---

## Key Mathematical & Numerical Insight

The per-pixel normal matrix $M = s I_2 + u u^T$ ($u = [\alpha, 1 - \alpha]^T$,
$s = \sum_j w_j + \lambda_a > 0$) has condition number $\kappa_2(M) = 1 + q(\alpha) / s \to \infty$
as $s \to 0^+$. In IEEE 754 arithmetic, explicitly inverting $M$ by Cramer's rule fails across
valid parameter ranges (`ZeroDivisionError` / `NaN`, silent collapse, or $O(u / \varepsilon_r)$
precision loss).

Applying **Sherman-Morrison** with a **max-scaled signed-ratio 3-lerp tree** and **factored
compositing residual** eliminates the $s$-division completely:

$$r = \alpha (I - \bar{F}) + (1 - \alpha)(I - \bar{B}), \qquad
F^* = \bar{F} + \frac{\alpha}{s + q(\alpha)} r, \qquad
B^* = \bar{B} + \frac{1 - \alpha}{s + q(\alpha)} r$$

Because $s + q(\alpha) \ge 1/2$ for all $\alpha \in [0, 1]$ and $s > 0$, branching cleanly at
$\max_j w_j \le \Omega / 16$ vs $> \Omega / 16$ delivers:

- **Zero overflow, underflow, or `NaN`** across all finite $\varepsilon_r, \omega \in (0, \Omega]$
  (FP16, BF16, FP32, FP64).
- **Exact constant-field preservation** ($r = 0$ bit-for-bit even when $\alpha + \mathrm{fl}(1-\alpha) \ne 1$).
- **Strict convex-hull containment** for the 4-neighbor weighted mean (zero 1-ULP overshoot).
- **Uniform-in-$\varepsilon_r$ $O(u)$ single-step forward error** independent of $\kappa_2(M)$.
- **Uniform-in-$\varepsilon_r$ $5/4$-Lipschitz grid stability**, Red-Black data-race freedom, and
  exact fixed-point equivalence with simultaneous clamped Jacobi.

---

## Module Map (10 Lean 4 Modules — 0 `sorry`, 0 Custom Axioms)

```txt
FastMLFE2.lean                      ← umbrella import
FastMLFE2/
├── LocalEquation.lean              ← anchored/unanchored LocalContext, HasDerivAt, κ₂(M), channel reuse
├── MeanResidual.lean               ← Sherman-Morrison form, factored residual, gain & near-binary bounds
├── Clamping.lean                   ← [0,1] clamping, inside vs end witness, anchored uniqueness repair
├── Iteration.lean                  ← binary α degeneration, local Jacobi contraction, relaxed updates
├── Grid.lean                       ← 2D Fin h × Fin w stencil, Red-Black race freedom & FP equiv, k-hop
├── Multilevel.lean                 ← pyramid schedule, resize non-expansiveness, 5/4-Lipschitz stability
└── IEEE754/
    ├── Model.lean                  ← FloatFormat (fp16/bf16/fp32/fp64), RoundingModel, flSignedLerp
    ├── Pathologies.lean            ← 6 machine-checked failure proofs for naive IEEE 754 Cramer solvers
    └── SafeSolver.lean             ← 3-lerp tree, dual-regime SM, end-to-end O(u) & pyramid bounds
```

See [docs/architecture.md](docs/architecture.md) for the dependency DAG and
Lean 4 ↔ C++20/CUDA correspondence, and [docs/paper-summary.md](docs/paper-summary.md) for the
paper-to-theorem map.

---

## Headline Machine-Checked Theorems

### Pillar 1 — Exact Real Theory

- **Variational Equivalence & Strict Minimality** (`LocalEquation.lean`):
  `det_normalMatrix_eq`, `solvesNormalEquation_unique`,
  `isCostStationary_iff_solvesNormalEquation`, `closedFormSolution_strict_global_minimizer`.
- **Conditioning, Mean-Residual & Binary $\alpha$** (`MeanResidual.lean`):
  `conditionNumber_eq`, `closedFormSolution_eq_meanResidualSolution`, `meanResidual_eq_factored`,
  `abs_closedForm_sub_mean_le`, `compositingResidual_closedForm`,
  `normalMatrix_alpha_zero`, `normalMatrix_alpha_one`, `nearBinary_low_proxy_error`,
  `nearBinary_high_proxy_error`.
- **Clamping & Anchor Repair** (`Clamping.lean`):
  `clamp01_nonexpansive`, `clampPlacement_inside_ne_end`,
  `unanchored_alpha_zero_fixedPoint_continuum`, `anchored_alpha_zero_fixedPoint_iff`.
- **Contraction, Grid Red-Black & Multilevel Stability** (`Iteration.lean`, `Grid.lean`, `Multilevel.lean`):
  `jacobiSpectralRadius_lt_one`, `jacobiStep_two_contraction`, `relaxed_factor_contractive`,
  `SameWeightData` (R/G/B channel reuse & iteration invariance), `clampedNeighbor_opposite_color`,
  `redBlackStep_fixedPoint_iff_clampedGridStep`, `gridStep_iterate_eq_on`,
  `gridSupDist_resize_le`, `gridSupDist_clampedGridStep_le` (`5/4`-Lipschitz),
  `multilevel_pair_simulation`.

### Pillar 2 — IEEE 754 Floating-Point Verification

- **6 Proved Naive-Cramer Pathologies** (`IEEE754/Pathologies.lean`):
  1. `cramer_diag_mul_overflow` / `cramer_overflow_binary32` — $s^2 > \Omega$ overflow in Cramer's determinant
  2. `cramer_absorption_zero_det` — $\mathrm{fl}(s + \alpha^2) = \alpha^2 \implies \det = 0$
  3. `cramerDetCancelCond_eq` / `cramerDetCancelCond_pymatting_default` — $O(1 / \varepsilon_r)$ cancellation blowup as $s \to 0^+$
  4. `unscaled_inv_weight_overflow` — $1 / W > \Omega$ blowup on subnormal weights
  5. `unscaled_weight_sum_overflow` — naive unscaled weight-sum overflow (`w > Ω / 4`)
  6. `unfactored_residual_const_drift` / `unfactored_residual_drift_witness` — constant-field drift when $\alpha + \mathrm{fl}(1-\alpha) \ne 1$
- **Certified End-to-End Safe Solver** (`IEEE754/SafeSolver.lean`):
  - `flLerpTree4_convex_hull` & `flLerpTree4_error`
  - `flSafeStep_const` & `flFactoredResidual_error`
  - `flGains_error` (both low/medium $hi \le \Omega / 16$ and huge-weight $hi > \Omega / 16$ regimes)
  - `flSafeStep_end_to_end_error` (uniform-in-$\varepsilon_r$ $O(u)$ master bound)
  - `grid_multi_iter_ieee754_error` & `pyramid_transfer_and_solve_ieee754_error`

---

## Certified C++20 / CUDA Engine & Benchmarks (`evaluation/`)

The [`evaluation/`](evaluation/) harness implements the exact Lean-verified algorithm in
templated C++20 (`float32` & `float64` with OpenMP, 128-bit SSE/FMA RGB interior sweeps, and
per-thread FTZ/DAZ strictly around sweeps) and CUDA (`float32`, `--fmad=false`).

### Accuracy & Speed on 2-vCPU Intel Xeon (AVX2 + FMA, GCC 13.3, OpenMP)

| Pattern & Size | `cpu` (Certified f32) | `cpu_f64` (Certified f64) | `pymatting_ml` | Speedup vs PyMatting | $\max |f_{32} - f_{64}|$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| `checkerboard` 512×512 | **10.60 ms** | 17.50 ms | 93.22 ms | **8.8×** | `3.78e-8` |
| `checkerboard` 1024×1024 | **40.27 ms** | 70.96 ms | 291.21 ms | **7.2×** | `3.78e-8` |
| `centered_vertical_step` 512×512 | **10.04 ms** | 17.18 ms | 117.20 ms | **11.7×** | `2.90e-8` |
| `centered_vertical_step` 1024×1024 | **40.89 ms** | 72.00 ms | 428.66 ms | **10.5×** | `2.90e-8` |

Across the full IEEE 754 stress sweep ($\varepsilon_r \in [1.4 \times 10^{-45},\; 3.0 \times 10^{38}]$
including subnormal $\varepsilon_r$ + normal $\omega$ mixed regimes), certified `cpu` (`float32`)
remains 100% finite with $\max |f_{32} - f_{64}| \le 2.9 \times 10^{-8}$, whereas PyMatting
collapses (`5.0e-1`) at $\varepsilon_r = 3 \times 10^{38}$ and loses precision or divides by zero
in single-precision Cramer form.

---

## Build & Verification

### Lean 4 Library (`v4.28.0` + Mathlib `v4.28.0`)

```bash
# Fetch Mathlib prebuilt cache (first time)
lake exe cache get

# Build all 10 modules and verify all proofs (0 errors, 0 warnings, 0 sorry)
lake build

# Type-check a single module
lake env lean FastMLFE2/IEEE754/SafeSolver.lean
```

### Evaluation Harness (C++20 / Python / CUDA)

```bash
cd evaluation
uv sync
uv run ruff check .
uv run pytest -v
uv run python scripts/benchmark_backends.py --fp-stress --size 512x512 --repeats 5 --idle-seconds 0
```

## Project Structure

| Path | Role |
| --- | --- |
| `FastMLFE2.lean`, `FastMLFE2/` | 10-module Lean 4 formalization (Exact Real + IEEE 754) |
| `evaluation/` | Certified C++20/CUDA/Python solver, metrics, benchmarks & 199 pytest tests |
| `docs/` | Architecture & paper correspondence ([index](docs/README.md)) |
| `lakefile.toml`, `lean-toolchain` | Lake configuration and Lean `v4.28.0` version pin |

## License

See repository for license information.
