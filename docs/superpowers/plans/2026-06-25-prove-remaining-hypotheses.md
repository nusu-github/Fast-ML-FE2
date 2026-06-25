# Remaining Hypotheses Proof Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development
> (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use
> checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add Lean theorem slices for hypotheses 7-11 that fit the current FastMLFE2 theory.

**Architecture:** Prefer small local and abstract theorems over new implementation models. Reuse
the existing near-binary, multilevel proxy, locality, global-minimality, and conditioning modules.

**Tech Stack:** Lean 4, mathlib, Lake.

---

### Task 1: Hypothesis 7 Local Weighted Foreground Bounds

**Files:**
- Modify: `FastMLFE2/Theorems/Approximation/NearBinary.lean`

- [x] **Step 1: Add weighted foreground distance definitions**

Add local definitions for foreground weighted absolute and squared distances:

```lean
def foregroundWeightedAbsDistance (ctx : LocalContext ι) (x y : LocalUnknown) : ℝ :=
  ctx.alphaCenter * |foreground x - foreground y|

def foregroundWeightedSqDistance (ctx : LocalContext ι) (x y : LocalUnknown) : ℝ :=
  ctx.alphaCenter * (foreground x - foreground y) ^ 2
```

- [x] **Step 2: Prove branch-specific bounds**

Prove low-alpha bounds using existing
`foreground_closedFormSolution_sub_binaryZeroCtx_le_of_alpha_le_tau` specialized at
`τ = ctx.alphaCenter`, and high-alpha bounds using
`foreground_closedFormSolution_sub_binaryOneCtx_le`.

- [x] **Step 3: Check the file**

Run:

```bash
lake env lean FastMLFE2/Theorems/Approximation/NearBinary.lean
```

Expected: exit 0.

### Task 2: Hypothesis 8 Level-Wise Error Budget Algebra

**Files:**
- Modify: `FastMLFE2/Theorems/Grid/MultilevelProxySimulation.lean`
- Modify: `FastMLFE2/Theorems/Grid/CanonicalMultilevelProxyStability.lean`

- [x] **Step 1: Add a scaled run-series theorem**

Add an abstract theorem showing that if each level's `runGap` is bounded by a supplied budget,
then `runSeries` is bounded by the corresponding weighted sum over later gain products.

- [x] **Step 2: Connect canonical proxy bounds**

Add a canonical corollary explaining that the existing multilevel exact-vs-proxy theorem already
uses the expression `runSeries`, which is the formal version of the level-wise allocation budget.

- [x] **Step 3: Check affected files**

Run:

```bash
lake env lean FastMLFE2/Theorems/Grid/MultilevelProxySimulation.lean
lake env lean FastMLFE2/Theorems/Grid/CanonicalMultilevelProxyStability.lean
```

Expected: exit 0.

### Task 3: Hypothesis 9 Jacobi Dependency Cone Slice

**Files:**
- Modify: `FastMLFE2/Theorems/Grid/PropagationRadius.lean`

- [x] **Step 1: Add evaluation-support propagation**

Define finite-support dependency expansion:

```lean
def propagationSupport (N : Neighborhood κ) (k : Nat) (S : Finset κ) : Finset κ :=
  S.biUnion (propagationNeighborhood N k)
```

- [x] **Step 2: Prove k-step dependency on propagated support**

Show that if two states agree on `propagationSupport N k S`, then their `k` Jacobi iterates
agree on every pixel in `S`.

- [x] **Step 3: Check propagation-radius file**

Run:

```bash
lake env lean FastMLFE2/Theorems/Grid/PropagationRadius.lean
```

Expected: exit 0.

### Task 4: Hypothesis 10 Global Linear Core Positive Definiteness Slice

**Files:**
- Modify: `FastMLFE2/Theorems/Solvability/GlobalMinimality.lean`

- [x] **Step 1: Expose local quadratic strict positivity**

Add a theorem that the local normal-matrix quadratic form is positive for nonzero local
differences under `CoreMathAssumptions`.

- [x] **Step 2: Relate strict positivity to local SPD interpretation**

State a theorem with the global-linearity interpretation at the local block level: a positive
regularized local block contributes a strictly positive quadratic form for nonzero two-vector
directions.

- [x] **Step 3: Check the file**

Run:

```bash
lake env lean FastMLFE2/Theorems/Solvability/GlobalMinimality.lean
```

Expected: exit 0.

### Task 5: Hypothesis 11 Mixed-Precision Condition Map Bounds

**Files:**
- Modify: `FastMLFE2/Theorems/Solvability/Conditioning.lean`

- [x] **Step 1: Add monotonicity in total weight**

Prove that if `ctx₁.totalWeight ≤ ctx₂.totalWeight` and the alpha quadratic numerator is bounded
by `1`, then the worst-case upper envelope `1 + 1 / totalWeight` decreases as weight increases.

- [x] **Step 2: Add quality-budget sufficient condition**

Define a local roundoff envelope and prove that `C * localConditionNumber ctx * u ≤ ε` is a
sufficient condition for a local relative-error budget.

- [x] **Step 3: Check the file**

Run:

```bash
lake env lean FastMLFE2/Theorems/Solvability/Conditioning.lean
```

Expected: exit 0.

### Task 6: Final Verification

**Files:**
- Verify all changed Lean files.

- [x] **Step 1: Run full build**

Run:

```bash
lake build
```

Expected: exit 0, allowing existing linter warnings.

- [x] **Step 2: Review git status**

Run:

```bash
git status --short
```

Expected: only intentional plan/Lean edits plus pre-existing untracked `AGENTS.md`.
