# FastMLFE2 Hypothesis Validation Design

## Purpose

Validate the most immediately actionable optimization and proof hypotheses for FastMLFE2
without changing the mathematical meaning of the current estimator. The first validation
package covers two coordinated tracks:

- Performance track: hypotheses 1, 2, and 4, focused on CPU implementation variants and
  benchmark evidence in the current non-CUDA environment.
- Lean track: hypotheses 5-6, focused on theorem statements that connect the existing
  near-binary implementation behavior to explicit quality bounds.

This design intentionally does not implement hypotheses 3 or 7-11. They remain roadmap items
until the first package produces performance and proof evidence.

## Current Context

The Lean library models one-pixel, one-channel foreground/background estimation through
`FastMLFE2.Core.LocalContext`, `localCost`, `normalMatrix`, `rhs`, and
`closedFormSolution`. Grid-level execution is built through canonical `Fin h x Fin w`
geometry and abstract Jacobi updates.

The evaluation harness implements practical CPU and GPU estimators. The CPU path uses C++
through nanobind, while the GPU path uses CuPy raw kernels. Both use the same local
mean-residual mathematics but differ from the canonical Lean simultaneous-Jacobi surface in
important implementation details, especially red-black sweeps and fused resize/update paths.
This validation package assumes the current environment has no CUDA-capable GPU, so GPU
experiments are documented as follow-up work rather than implemented or benchmarked now.

The first validation package should measure those implementation details directly while
keeping Lean proof work scoped to local exact-vs-proxy claims that can later be lifted to
grid and multilevel results.

## Scope

In scope:

- Add benchmarkable CPU implementation variants for hypotheses 1, 2, and 4 behind explicit
  opt-in paths.
- Add pytest coverage that compares each variant against the current implementation using
  numeric tolerances, not bit equality.
- Add or draft Lean theorem statements for hypotheses 5-6 in the existing theorem hierarchy.
- Record benchmark outputs and proof status in a small results document or table.

Out of scope for this package:

- Replacing the default CPU estimator path before evidence is collected.
- Implementing or benchmarking CUDA/GPU variants in this environment.
- Proving red-black global equivalence in Lean.
- Implementing dependency-cone pruning, global PCG/SOR solvers, or mixed precision.
- Optimizing asymmetric low/high thresholds or level-wise threshold allocation beyond
  identifying the theorem dependencies they will need.

## Performance Track

### Hypothesis 1: Cache Normalized Weights

Current coefficient storage broadly contains four neighbor weights plus reciprocal/gain
coefficients such as `1/W`, `1/(W+1)`, `alpha/(W+q)`, and `(1-alpha)/(W+q)`.

Variant:

- Store four normalized weights `lambda_j = w_j / W`.
- Compute `mu_F = sum_j lambda_j * F_j` and `mu_B = sum_j lambda_j * B_j` directly.
- Preserve branch-specific correction coefficients:
  - middle alpha: `alpha/(W+q)` and `(1-alpha)/(W+q)`.
  - near-binary alpha: `1/(W+1)` plus one reusable or unused slot.

Expected benefit:

- Remove six per-pixel, per-iteration RGB multiplications by `invW` for foreground and
  background means.
- Potentially reduce coefficient storage from roughly eight floats per pixel to about six
  floats per pixel when branch-specific coefficient layouts are shared.

Validation:

- Add a CPU C++ variant first, because it is easiest to test deterministically.
- Compare against the current CPU path on synthetic patterns and random fixed seeds.
- Measure runtime, maximum absolute foreground/background difference, SAD, MSE, and GRAD.
- Require no NaNs, no values outside `[0, 1]`, and bounded numeric drift.

Risks:

- Float32 rounding order changes, so bit equality is not expected.
- Reduced coefficient storage may improve memory pressure but not runtime if computation
  remains dominant for small images.

### Hypothesis 2: Store Symmetric Edge Weights Once

Neighbor weights satisfy `w_ij = w_ji` for internal grid edges. The current four-weight
per-pixel layout duplicates horizontal and vertical internal edge weights.

Variant:

- Store horizontal edge weights once and vertical edge weights once.
- Generate boundary self-edge weights from `epsilonR` rather than storing them.
- Benchmark independently from hypothesis 1 because the access pattern changes.

Expected benefit:

- Reduce stored edge-weight data from about `4N` floats to about `2N` floats.
- Improve memory bandwidth behavior on large images.

Validation:

- Prototype an independent CPU coefficient/update variant.
- Compare coefficient construction time, update time, and full estimator time.
- Include image sizes where memory bandwidth is likely to matter, such as `1024x1024` and
  `1536x1536`.

Risks:

- Less contiguous per-pixel access may offset the storage reduction.
- Boundary handling must be tested carefully on `1x1`, thin, and small images.

### Hypothesis 3: Launch Only Active GPU Red-Black Pixels

The current GPU red-black kernel launches all pixels and returns early for the inactive
parity.

Variant:

- Launch only target-color pixels.
- Map a compact thread index to `(x, y)` by deriving the active parity coordinate.
- Keep the same red/black order, neighbor reads, and write set.

Expected benefit:

- Avoid launching roughly half of the threads that immediately return.
- Reduce branch overhead and improve occupancy behavior.

Deferred validation:

- Do not implement or benchmark this variant in the current package because this environment
  has no CUDA-capable GPU.
- Keep the hypothesis as a follow-up item for a CUDA environment.
- When CUDA is available, add a GPU variant selected explicitly by benchmark code, compare
  against current GPU and CPU outputs, and measure kernel time plus full estimator time.

Risks:

- The index mapping is slightly more complex for odd widths.
- Performance benefit may be workload-dependent if launch overhead or memory traffic dominates.

Follow-up candidate:

- Precompute low/middle/high alpha index lists for red and black parities and run branchless
  kernels after the compact parity launch has been validated in a CUDA environment.

### Hypothesis 4: Fuse CPU Resize and First Red-Black Update

The GPU path already fuses resize with the first update at a new level. The CPU main path
currently writes a full resized foreground/background buffer before red and black updates.

Variant:

- For red pixels, read resized old values on demand from the previous level.
- For black pixels, read updated red neighbors from the new level and old black or boundary
  values from on-demand resized previous-level values.
- Avoid writing a full resized buffer when entering a new level.

Expected identity:

```text
RB(resize(x)) = fusedBlack(fusedRed(x), x)
```

where the right side uses previous-level values only where the unfused red-black result would
still see resized old values.

Validation:

- Use existing C++ helper paths where possible.
- Add focused tests comparing the current resize-then-RB result with the fused result on small
  odd/even shapes, `1x1`, thin grids, and random grids.
- Benchmark full CPU estimator time after correctness tests pass.

Risks:

- Red-black ordering makes this more subtle than a pure Jacobi fusion.
- Boundary self-neighbor behavior must match the current CPU path exactly.

## Lean Track

### Hypothesis 5: Generalize Near-Binary Proxy Bounds to Arbitrary Alpha

Current grid-level near-binary reasoning is strongest when all pixels are near-binary. The
implementation, however, uses exact behavior for middle alpha values. The theorem track should
model the branch behavior directly:

- If `alpha <= tau`, use the low-alpha proxy and prove error `<= 4 * tau`.
- If `1 - alpha <= tau`, use the high-alpha proxy and prove error `<= 4 * tau`.
- Otherwise use the exact closed-form solution and prove error `= 0`.

Target:

```text
|T(x) - T_tilde_tau(x)|_infty <= 4 * tau
```

for every alpha in `[0, 1]`, with the proxy defined by case analysis.

Initial proof location:

- Prefer `FastMLFE2/Theorems/Approximation/NearBinary.lean` for local theorems.
- Add grid-level wrappers only after the local theorem compiles cleanly.

Likely dependencies:

- Existing near-binary component bounds.
- Existing closed-form/mean-residual characterization.
- Basic case analysis over `alpha <= tau` and `1 - alpha <= tau`.

Success criteria:

- A theorem statement and proof for the local one-step bound.
- No new axioms.
- No statement changes to existing public theorems unless explicitly approved later.

### Hypothesis 6: Bound Near-Binary Local Cost Increase by O(tau^2)

The goal is an objective-based quality theorem rather than only a pixel-value distance theorem.
For one channel, use the quadratic form around the exact minimizer:

```text
L(z_proxy) - L(z*) <= 20 * (W_i + 1) * tau^2
```

Under the tighter form:

```text
|delta_F| <= 2 * tau
|delta_B| <= 4 * tau
|delta|_2^2 <= 20 * tau^2
lambda_max(A_i) = W_i + q(alpha_i)
q(alpha_i) <= 1
```

The RGB corollary should multiply the one-channel result by three:

```text
Delta L_RGB <= 60 * (W_i + 1) * tau^2
```

Initial proof location:

- Start in `FastMLFE2/Theorems/Approximation/NearBinary.lean` if it is purely local.
- If a reusable quadratic expansion around the minimizer is missing, add it near
  `FastMLFE2/Theorems/Solvability/GlobalMinimality.lean` or a small sibling file.

Likely dependencies:

- Existing global minimality and quadratic-cost expansion lemmas.
- Existing conditioning/eigenvalue facts for `W + q(alpha)`.
- Component error bounds from hypothesis 5 or existing near-binary bounds.

Success criteria:

- A local one-channel theorem with explicit assumptions.
- A simple RGB corollary if the per-channel statement is stable.
- Clear documentation of any missing reusable quadratic lemma.

## Benchmark Matrix

Each performance variant should be benchmarked on:

- Patterns: `saturating_slab`, `centered_vertical_step`, `shifted_vertical_step_pair`,
  `checkerboard`, and at least one random seeded image/alpha case.
- Sizes: small correctness sizes, `256x256`, `1024x1024`, and `1536x1536` where practical.
- Backends: CPU for hypotheses 1, 2, and 4.

Hypothesis 3 is excluded from this benchmark matrix until a CUDA environment is available.

Metrics:

- Runtime mean, median, and standard deviation.
- Speedup against the current backend.
- Max absolute difference for foreground and background.
- SAD, MSE, and GRAD difference against the current backend output.
- Coefficient storage floats per pixel where applicable.

## Testing Strategy

Performance variants:

- Add narrow unit tests for coefficient construction and boundary behavior.
- Add estimator agreement tests with fixed random seeds.
- Keep tolerances explicit and justified by float32 rounding changes.
- Keep all variants opt-in until benchmark evidence supports changing defaults.

Lean theorems:

- Use file-level checks with `lake env lean <file>` during iteration.
- Run `lake build` before considering theorem work complete.
- Search existing project/mathlib lemmas before adding proof machinery.
- Do not add axioms or weaken existing theorem statements.

## Decision Gates

Gate 1: local correctness

- Variant-specific unit tests pass.
- Lean theorem statements type-check, or blockers are documented.

Gate 2: numerical agreement

- Estimator agreement tests pass within explicit tolerances.
- No output range regressions.

Gate 3: performance evidence

- Benchmarks show whether each implementation hypothesis is worth keeping.
- Results table identifies wins, regressions, and inconclusive cases.

Gate 4: integration decision

- Promote only variants with clear benefit and manageable complexity.
- Keep inconclusive variants behind experimental paths or remove them.
- Use Lean results from hypotheses 5-6 to guide later threshold and quality-budget work.

## Roadmap After This Package

If this package succeeds, the next package should consider:

- Hypothesis 3: active-pixel-only GPU red-black launches in a CUDA environment.
- Hypothesis 7: asymmetric low/high thresholds for foreground-weighted metrics.
- Hypothesis 8: per-level threshold allocation using multilevel stability coefficients.
- Hypothesis 9: dependency-cone pruning for sparse translucent supports.
- Hypothesis 10: global SPD formulation and block iterative solvers.
- Hypothesis 11: condition-number-based mixed precision.

These should be designed separately because they require broader semantics or larger
implementation changes than the first validation package.
