# Architecture

**Fast-ML-FE2** uses a compact **two-pillar** Lean 4 architecture paired with a bit-for-bit
corresponding C++20 / CUDA implementation in `evaluation/`:

1. **Pillar 1 — Exact Real Theory** (`6` modules): formalizes Germer et al.'s per-pixel local
   quadratic objective, normal equation, Sherman-Morrison mean-residual form, clamping, Jacobi
   contraction, 2D Red-Black Gauss-Seidel grid semantics, and coarse-to-fine multilevel pyramid.
2. **Pillar 2 — IEEE 754 Floating-Point Verification** (`3` modules): formalizes IEEE 754 binary
   formats (`fp16`, `bf16`, `fp32`, `fp64`), proves all 6 numerical pathologies of naive $2 \times 2$
   Cramer implementations, and certifies the overflow-free, constant-field-preserving,
   uniform-in-$\varepsilon_r$ $O(u)$ safe solver executed by C++20 and CUDA.

---

## Module Dependency DAG

```mermaid
flowchart TD
    M["FastMLFE2/IEEE754/Model.lean<br/>FloatFormat, RoundingModel, SignedWeight, flSignedLerp"]
    LE["FastMLFE2/LocalEquation.lean<br/>LocalContext, localCost, normalMatrix, HasDerivAt, κ₂(M)"]
    MR["FastMLFE2/MeanResidual.lean<br/>Sherman-Morrison, factored residual, near-binary bounds"]
    CL["FastMLFE2/Clamping.lean<br/>clamp01, box bounds, inside vs end, anchored uniqueness"]
    IT["FastMLFE2/Iteration.lean<br/>binary α, local Jacobi contraction, relaxed updates"]
    GR["FastMLFE2/Grid.lean<br/>Fin h × Fin w, Red-Black race freedom & FP equivalence, k-hop"]
    ML["FastMLFE2/Multilevel.lean<br/>pyramid schedule, resize non-expansiveness, 5/4-Lipschitz"]
    PA["FastMLFE2/IEEE754/Pathologies.lean<br/>6 machine-checked failure modes of naive Cramer"]
    SS["FastMLFE2/IEEE754/SafeSolver.lean<br/>3-lerp tree, dual-regime SM, O(u) master & pyramid bounds"]
    UM["FastMLFE2.lean<br/>umbrella import"]

    LE --> MR
    MR --> CL
    MR --> IT
    CL --> GR
    GR --> ML
    M --> PA
    MR --> PA
    M --> SS
    ML --> SS
    LE --> UM
    MR --> UM
    CL --> UM
    IT --> UM
    GR --> UM
    ML --> UM
    PA --> UM
    SS --> UM
```

---

## Pillar 1: Exact Real Theory (`FastMLFE2/`)

| Module | Role | Headline Theorems |
| --- | --- | --- |
| [`LocalEquation.lean`](../FastMLFE2/LocalEquation.lean) | Unified anchored/unanchored `LocalContext`, `localCost`, `normalMatrix`, `rhs`, `closedFormSolution` | `det_normalMatrix_eq`, `solvesNormalEquation_unique`, `isCostStationary_iff_solvesNormalEquation`, `closedFormSolution_strict_global_minimizer` |
| [`MeanResidual.lean`](../FastMLFE2/MeanResidual.lean) | Rank-1 conditioning $\kappa_2(M)$, Sherman-Morrison mean-residual form, factored residual, binary/near-binary bounds | `conditionNumber_eq`, `closedFormSolution_eq_meanResidualSolution`, `meanResidual_eq_factored`, `compositingResidual_closedForm`, `normalMatrix_alpha_zero`, `nearBinary_low_proxy_error`, `nearBinary_high_proxy_error` |
| [`Clamping.lean`](../FastMLFE2/Clamping.lean) | `[0, 1]` box projection, inside vs end clamping, anchored vs unanchored fixed-point uniqueness | `clamp01_nonexpansive`, `clampPlacement_inside_ne_end`, `unanchored_alpha_zero_fixedPoint_continuum`, `anchored_alpha_zero_fixedPoint_iff` |
| [`Iteration.lean`](../FastMLFE2/Iteration.lean) | Local Jacobi contraction, relaxed updates, perturbed contraction | `jacobiSpectralRadius_lt_one`, `jacobiStep_two_contraction`, `relaxed_factor_contractive`, `perturbed_contraction_uniform` |
| [`Grid.lean`](../FastMLFE2/Grid.lean) | 2D `Fin h × Fin w` clamped 4-connected stencil, channel/iter weight reuse, Red-Black Gauss-Seidel, $k$-hop locality | `SameWeightData`, `clampedNeighbor_opposite_color`, `redBlackStep_fixedPoint_iff_clampedGridStep`, `gridStep_iterate_eq_on` |
| [`Multilevel.lean`](../FastMLFE2/Multilevel.lean) | Pyramid schedule, nearest-neighbor resize, uniform-in-$\varepsilon_r$ Lipschitz stability, generic pair simulation | `gridSupDist_resize_le`, `gridSupDist_clampedGridStep_le` (`5/4`-Lipschitz), `multilevel_pair_simulation` |

---

## Pillar 2: IEEE 754 Floating-Point Verification (`FastMLFE2/IEEE754/`)

| Module | Role | Headline Theorems |
| --- | --- | --- |
| [`Model.lean`](../FastMLFE2/IEEE754/Model.lean) | Parametric `FloatFormat` (`fp16`, `bf16`, `fp32`, `fp64`), faithful `RoundingModel` (with `rd_idem` and `rd_abs_error_le_abs`), FMA lerp hull | `flFma_lerp_convex_hull`, `flFma_lerp_const`, `minSubnormal_eq_two_mul_u_mul_minNormal` |
| [`Pathologies.lean`](../FastMLFE2/IEEE754/Pathologies.lean) | Machine-checked counterexamples and lower bounds for all 6 naive IEEE 754 Cramer failure modes | `cramer_diag_mul_overflow`, `cramer_absorption_zero_det`, `cramerDetCancelCond_eq`, `unscaled_inv_weight_overflow`, `unscaled_weight_sum_overflow`, `unfactored_residual_const_drift` |
| [`SafeSolver.lean`](../FastMLFE2/IEEE754/SafeSolver.lean) | `SignedWeight`, max-scaled 3-lerp tree, factored residual, dual-regime Sherman-Morrison gains, full grid & pyramid error transfer | `flLerpTree4_convex_hull`, `flLerpTree4_error`, `flSafeStep_const`, `flFactoredResidual_error`, `flGains_error`, `flSafeStep_end_to_end_error`, `grid_multi_iter_ieee754_error`, `pyramid_transfer_and_solve_ieee754_error` |

---

## Certified Correspondence: Lean 4 ↔ C++20 / CUDA

Every arithmetic step in `evaluation/cpp/solver.hpp` (instantiated for both `float` and `double`)
and `evaluation/src/fastmlfe2_eval/estimator/_gpu.py` (CUDA `float32`, compiled with
`--fmad=false` for strict rounding semantics) mirrors `FastMLFE2/IEEE754/SafeSolver.lean`:

| Stage | Lean 4 Specification (`SafeSolver.lean`) | C++20 (`cpp/solver.hpp`) & CUDA (`_gpu.py`) |
| --- | --- | --- |
| **1. Weight scaling & subnormal lift** | Normalize 4 neighbor weights by $hi = \max_j w_j$ | Mixed-regime lift when $\varepsilon_r < 8 \cdot \text{min\_normal}$ and $\max(\varepsilon_r, \omega) \le \Omega_{\text{hi}} / s_{\text{up}}$; divide by `hi` (guarded `inv_hi`) to get $u_j \in [0, 1]$, $U = \sum u_j \in [1, 4]$ |
| **2. Signed-ratio 3-lerp tree** | `SignedWeight` (`useB`, `weight ∈ [0, 1/2]`) + `flLerpTree4` | Precompute 3 signed ratios `(t01, t23, t0123)` using IEEE 754 `signbit` (handling `-0.0`); evaluate `signed_lerp` twice at leaves and once at root for strict convex-hull containment |
| **3. Factored compositing residual** | `flFactoredResidual`: $\alpha (I - \bar{F}) + \mathrm{fl}(1 - \alpha)(I - \bar{B})$ | Exact zero residual $r = 0$ on constant fields $I = \bar{F} = \bar{B}$, eliminating Pathology #6 |
| **4. Dual-regime Sherman-Morrison** | `flGains`: branch at $hi \le \Omega / 16$ vs $hi > \Omega / 16$ | Branch at exact `0x1.fffffep+123f` (FP32) / `DBL_MAX / 16` (FP64); computes $g_F, g_B$ without `hi * U` overflow or subnormal blowup |
| **5. Red-Black Gauss-Seidel sweeps** | `Grid.redBlackStep` + `clampedNeighbor_opposite_color` | Parallel OpenMP (CPU, deterministic across thread counts) with per-thread `ScopedFTZDAZ` strictly around sweeps + 128-bit SSE/FMA RGB interior kernel; CUDA checkerboard kernel on GPU |

---

## Verification Gates

- **Lean 4**: `lake build` compiles all 10 modules with `relaxedAutoImplicit = false`,
  `weak.linter.mathlibStandardSet = true`, 0 errors, 0 warnings, 0 `sorry`, and 0 custom axioms
  (only standard `[propext, Classical.choice, Quot.sound]`).
- **Evaluation**: `cd evaluation && uv run ruff check . && uv run pytest -v` verifies C++20
  `float32`/`float64`, metrics, synthetic patterns, and the full IEEE 754 pathology suite
  (`tests/test_numerical_stability.py`).
