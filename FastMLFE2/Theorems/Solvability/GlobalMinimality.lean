import FastMLFE2.Theorems.Solvability.ClosedForm
import FastMLFE2.Theorems.Solvability.Invertibility

namespace FastMLFE2.Theorems

/-!
# Global minimality of the closed-form solution

The local cost function is a convex quadratic:
  localCost g = gᵀ M g − 2 rhsᵀ g + C
where M = normalMatrix is positive definite under `CoreMathAssumptions`.
Therefore the unique stationary point `closedFormSolution` is the global minimizer.
-/

open FastMLFE2.Core
open FastMLFE2.Assumptions
open FastMLFE2.Core.LocalContext

namespace LocalContext

variable {ι : Type*} [Fintype ι]

/-- The 2×2 quadratic form `d^T M d` is non-negative when M = normalMatrix is
positive definite. Proof: complete the square using `det M > 0` and `diag > 0`. -/
private theorem normalMatrix_quadratic_form_nonneg
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (d : LocalUnknown) :
    0 ≤ (ctx.alphaCenter ^ 2 + ctx.totalWeight) * foreground d ^ 2 +
      2 * (ctx.alphaCenter * (1 - ctx.alphaCenter)) * (foreground d * background d) +
      ((1 - ctx.alphaCenter) ^ 2 + ctx.totalWeight) * background d ^ 2 := by
  set a := ctx.alphaCenter ^ 2 + ctx.totalWeight with ha_def
  set b := (1 - ctx.alphaCenter) ^ 2 + ctx.totalWeight with hb_def
  set c := ctx.alphaCenter * (1 - ctx.alphaCenter) with hc_def
  set x := foreground d
  set y := background d
  have ha : 0 < a := by
    simp only [ha_def]; linarith [totalWeight_pos ctx, sq_nonneg ctx.alphaCenter]
  have hdet : 0 < a * b - c ^ 2 := by
    have := normalMatrix_det_pos ctx
    rw [normalMatrix_det] at this
    simp only [LocalContext.weightedMeanDenom] at this
    nlinarith [totalWeight_pos ctx]
  nlinarith [sq_nonneg (a * x + c * y), sq_nonneg y,
    show a * (a * x ^ 2 + 2 * c * (x * y) + b * y ^ 2) =
        (a * x + c * y) ^ 2 + (a * b - c ^ 2) * y ^ 2 by ring]

/-- The local normal matrix is strictly positive on every nonzero local direction. -/
theorem normalMatrix_quadratic_form_pos_of_ne_zero
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] {d : LocalUnknown}
    (hd : d ≠ 0) :
    0 < (ctx.alphaCenter ^ 2 + ctx.totalWeight) * foreground d ^ 2 +
      2 * (ctx.alphaCenter * (1 - ctx.alphaCenter)) * (foreground d * background d) +
      ((1 - ctx.alphaCenter) ^ 2 + ctx.totalWeight) * background d ^ 2 := by
  set x := foreground d
  set y := background d
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨hx, hy⟩
    apply hd
    ext i
    fin_cases i
    · simpa [x, foreground] using hx
    · simpa [y, background] using hy
  have hsq_pos : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy_ne with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]
  have hW : 0 < ctx.totalWeight := totalWeight_pos ctx
  have hlinear_nonneg : 0 ≤ (ctx.alphaCenter * x + (1 - ctx.alphaCenter) * y) ^ 2 :=
    sq_nonneg _
  have hdecomp :
      (ctx.alphaCenter ^ 2 + ctx.totalWeight) * x ^ 2 +
        2 * (ctx.alphaCenter * (1 - ctx.alphaCenter)) * (x * y) +
        ((1 - ctx.alphaCenter) ^ 2 + ctx.totalWeight) * y ^ 2 =
      ctx.totalWeight * (x ^ 2 + y ^ 2) +
        (ctx.alphaCenter * x + (1 - ctx.alphaCenter) * y) ^ 2 := by
    ring
  rw [hdecomp]
  nlinarith [mul_pos hW hsq_pos, hlinear_nonneg]

/-- The neighbor contribution to localCost splits as a sum of individual terms.
Each `(f - fj)^2` expands to `f^2 - 2*f*fj + fj^2`, yielding W*f^2 - 2*fS*f + ∑wj*fj^2`. -/
private theorem neighborSum_expand (ctx : LocalContext ι) (f b : ℝ) :
    (∑ j, ctx.neighborWeight j *
        ((f - ctx.fgNeighbor j) ^ 2 + (b - ctx.bgNeighbor j) ^ 2)) =
      ctx.totalWeight * f ^ 2 - 2 * f * ctx.foregroundSum +
        (∑ j, ctx.neighborWeight j * ctx.fgNeighbor j ^ 2) +
        (ctx.totalWeight * b ^ 2 - 2 * b * ctx.backgroundSum +
        (∑ j, ctx.neighborWeight j * ctx.bgNeighbor j ^ 2)) := by
  have : ∀ j ∈ Finset.univ,
      ctx.neighborWeight j *
        ((f - ctx.fgNeighbor j) ^ 2 + (b - ctx.bgNeighbor j) ^ 2) =
      ctx.neighborWeight j * f ^ 2 - 2 * f * (ctx.neighborWeight j * ctx.fgNeighbor j) +
        ctx.neighborWeight j * ctx.fgNeighbor j ^ 2 +
        (ctx.neighborWeight j * b ^ 2 - 2 * b * (ctx.neighborWeight j * ctx.bgNeighbor j) +
        ctx.neighborWeight j * ctx.bgNeighbor j ^ 2) := fun j _ => by ring
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [LocalContext.totalWeight, LocalContext.foregroundSum, LocalContext.backgroundSum]

/-- Cost difference identity:
  `localCost g − localCost g* = (g − g*)^T M (g − g*)`. -/
theorem localCost_sub_closedForm_eq
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (g : LocalUnknown) :
    ctx.localCost g - ctx.localCost (closedFormSolution ctx) =
      (ctx.alphaCenter ^ 2 + ctx.totalWeight) *
          (foreground g - foreground (closedFormSolution ctx)) ^ 2 +
        2 * (ctx.alphaCenter * (1 - ctx.alphaCenter)) *
          ((foreground g - foreground (closedFormSolution ctx)) *
            (background g - background (closedFormSolution ctx))) +
      ((1 - ctx.alphaCenter) ^ 2 + ctx.totalWeight) *
          (background g - background (closedFormSolution ctx)) ^ 2 := by
  -- Extract the normal equation for the closed-form solution (before `set`)
  have hsolve := closedForm_solvesNormalEquation ctx
  have hfg : (ctx.alphaCenter ^ 2 + ctx.totalWeight) *
        foreground (closedFormSolution ctx) +
      ctx.alphaCenter * (1 - ctx.alphaCenter) * background (closedFormSolution ctx) =
      ctx.alphaCenter * ctx.imageValue + ctx.foregroundSum := by
    have h0 := closedForm_foreground_solves ctx
    rw [normalMatrix_mulVec_foreground, show ctx.rhs 0 = foreground ctx.rhs from rfl,
      rhs_foreground] at h0
    linarith
  have hbg : ctx.alphaCenter * (1 - ctx.alphaCenter) *
        foreground (closedFormSolution ctx) +
      ((1 - ctx.alphaCenter) ^ 2 + ctx.totalWeight) *
        background (closedFormSolution ctx) =
      (1 - ctx.alphaCenter) * ctx.imageValue + ctx.backgroundSum := by
    have h1 := closedForm_background_solves ctx
    rw [normalMatrix_mulVec_background, show ctx.rhs 1 = background ctx.rhs from rfl,
      rhs_background] at h1
    linarith
  -- Abbreviations (after extracting normal-equation hypotheses)
  set f := foreground g
  set b := background g
  set f' := foreground (closedFormSolution ctx)
  set b' := background (closedFormSolution ctx)
  set α := ctx.alphaCenter
  set W := ctx.totalWeight
  set I := ctx.imageValue
  set fS := ctx.foregroundSum
  set bS := ctx.backgroundSum
  -- Also set the constant sum terms so they cancel
  set C_fg := ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j ^ 2
  set C_bg := ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j ^ 2
  -- Expand localCost using definitions
  simp only [LocalContext.localCost, compositingResidual_eq]
  rw [neighborSum_expand, neighborSum_expand]
  -- Now it's a pure algebraic identity given hfg, hbg
  linear_combination 2 * (f - f') * hfg + 2 * (b - b') * hbg

/-- **Global minimality**: the closed-form solution minimizes the local cost function
over all `LocalUnknown` vectors. -/
theorem localCost_closedFormSolution_le
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (g : LocalUnknown) :
    ctx.localCost (closedFormSolution ctx) ≤ ctx.localCost g := by
  have hqf := normalMatrix_quadratic_form_nonneg ctx
    (mkLocalUnknown
      (foreground g - foreground (closedFormSolution ctx))
      (background g - background (closedFormSolution ctx)))
  simp only [foreground_mkLocalUnknown, background_mkLocalUnknown] at hqf
  linarith [localCost_sub_closedForm_eq ctx g]

/-- The closed-form solution has a strict local cost gap away from the minimizer. -/
theorem localCost_sub_closedForm_pos_of_ne
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] {g : LocalUnknown}
    (hg : g ≠ closedFormSolution ctx) :
    0 < ctx.localCost g - ctx.localCost (closedFormSolution ctx) := by
  let d : LocalUnknown :=
    mkLocalUnknown
      (foreground g - foreground (closedFormSolution ctx))
      (background g - background (closedFormSolution ctx))
  have hd : d ≠ 0 := by
    intro hzero
    apply hg
    ext i
    fin_cases i
    · have hfg : foreground d = 0 := by rw [hzero]; rfl
      simp [d] at hfg
      change foreground g = foreground (closedFormSolution ctx)
      rw [foreground_closedFormSolution]
      linarith
    · have hbg : background d = 0 := by rw [hzero]; rfl
      simp [d] at hbg
      change background g = background (closedFormSolution ctx)
      rw [background_closedFormSolution]
      linarith
  have hqf := normalMatrix_quadratic_form_pos_of_ne_zero (ctx := ctx) (d := d) hd
  rw [localCost_sub_closedForm_eq ctx g]
  simpa [d] using hqf

set_option maxHeartbeats 800000 in
-- The proof finishes with polynomial arithmetic over the expanded quadratic form.
theorem localCost_sub_closedForm_le_of_component_bounds
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (g : LocalUnknown)
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hfg : |foreground g - foreground (closedFormSolution ctx)| ≤ 2 * τ)
    (hbg : |background g - background (closedFormSolution ctx)| ≤ 4 * τ) :
    ctx.localCost g - ctx.localCost (closedFormSolution ctx) ≤
      20 * (ctx.totalWeight + 1) * τ ^ 2 := by
  have hα := CoreMathAssumptions.alphaCenterBounded (ctx := ctx)
  have hW0 : 0 ≤ ctx.totalWeight := (totalWeight_pos ctx).le
  set x := foreground g - foreground (closedFormSolution ctx)
  set y := background g - background (closedFormSolution ctx)
  set α := ctx.alphaCenter
  set β := 1 - ctx.alphaCenter
  set W := ctx.totalWeight
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have hβ0 : 0 ≤ β := by simp [β]; linarith
  have hβ1 : β ≤ 1 := by simp [β]; linarith
  have hαβ : α + β = 1 := by simp [α, β]
  have hW0' : 0 ≤ W := by simpa [W] using hW0
  have hfg_abs := abs_le.mp hfg
  have hbg_abs := abs_le.mp hbg
  have hx_abs : -(2 * τ) ≤ x ∧ x ≤ 2 * τ := by
    simpa [x] using hfg_abs
  have hy_abs : -(4 * τ) ≤ y ∧ y ≤ 4 * τ := by
    simpa [y] using hbg_abs
  have hx_sq : x ^ 2 ≤ (2 * τ) ^ 2 := by
    nlinarith
  have hy_sq : y ^ 2 ≤ (4 * τ) ^ 2 := by
    nlinarith
  have hsum_sq : x ^ 2 + y ^ 2 ≤ 20 * τ ^ 2 := by
    nlinarith [hx_sq, hy_sq]
  have hW_part : W * (x ^ 2 + y ^ 2) ≤ W * (20 * τ ^ 2) := by
    exact mul_le_mul_of_nonneg_left hsum_sq hW0'
  have hlin_low : -(4 * τ) ≤ α * x + β * y := by
    have hαx : α * (-(2 * τ)) ≤ α * x :=
      mul_le_mul_of_nonneg_left hx_abs.1 hα0
    have hβy : β * (-(4 * τ)) ≤ β * y :=
      mul_le_mul_of_nonneg_left hy_abs.1 hβ0
    calc
      -(4 * τ) ≤ α * (-(2 * τ)) + β * (-(4 * τ)) := by
        nlinarith [hαβ, hα0, hα1, hβ0, hβ1, hτ]
      _ ≤ α * x + β * y := add_le_add hαx hβy
  have hlin_high : α * x + β * y ≤ 4 * τ := by
    have hαx : α * x ≤ α * (2 * τ) :=
      mul_le_mul_of_nonneg_left hx_abs.2 hα0
    have hβy : β * y ≤ β * (4 * τ) :=
      mul_le_mul_of_nonneg_left hy_abs.2 hβ0
    calc
      α * x + β * y ≤ α * (2 * τ) + β * (4 * τ) := add_le_add hαx hβy
      _ ≤ 4 * τ := by
        nlinarith [hαβ, hα0, hα1, hβ0, hβ1, hτ]
  have hlin_sq : (α * x + β * y) ^ 2 ≤ (4 * τ) ^ 2 := by
    nlinarith [hlin_low, hlin_high]
  have hlin_part : (α * x + β * y) ^ 2 ≤ 16 * τ ^ 2 := by
    nlinarith [hlin_sq]
  rw [localCost_sub_closedForm_eq ctx g]
  change
    (α ^ 2 + W) * x ^ 2 + 2 * (α * β) * (x * y) + (β ^ 2 + W) * y ^ 2 ≤
      20 * (W + 1) * τ ^ 2
  have hquad :
      (α ^ 2 + W) * x ^ 2 + 2 * (α * β) * (x * y) + (β ^ 2 + W) * y ^ 2 =
        W * (x ^ 2 + y ^ 2) + (α * x + β * y) ^ 2 := by
    ring
  rw [hquad]
  nlinarith [hW_part, hlin_part, hW0', hτ]

set_option maxHeartbeats 800000 in
-- This swapped variant repeats the same quadratic arithmetic with the component bounds exchanged.
theorem localCost_sub_closedForm_le_of_swapped_component_bounds
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (g : LocalUnknown)
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hfg : |foreground g - foreground (closedFormSolution ctx)| ≤ 4 * τ)
    (hbg : |background g - background (closedFormSolution ctx)| ≤ 2 * τ) :
    ctx.localCost g - ctx.localCost (closedFormSolution ctx) ≤
      20 * (ctx.totalWeight + 1) * τ ^ 2 := by
  have hα := CoreMathAssumptions.alphaCenterBounded (ctx := ctx)
  have hW0 : 0 ≤ ctx.totalWeight := (totalWeight_pos ctx).le
  set x := foreground g - foreground (closedFormSolution ctx)
  set y := background g - background (closedFormSolution ctx)
  set α := ctx.alphaCenter
  set β := 1 - ctx.alphaCenter
  set W := ctx.totalWeight
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have hβ0 : 0 ≤ β := by simp [β]; linarith
  have hβ1 : β ≤ 1 := by simp [β]; linarith
  have hαβ : α + β = 1 := by simp [α, β]
  have hW0' : 0 ≤ W := by simpa [W] using hW0
  have hfg_abs := abs_le.mp hfg
  have hbg_abs := abs_le.mp hbg
  have hx_abs : -(4 * τ) ≤ x ∧ x ≤ 4 * τ := by
    simpa [x] using hfg_abs
  have hy_abs : -(2 * τ) ≤ y ∧ y ≤ 2 * τ := by
    simpa [y] using hbg_abs
  have hx_sq : x ^ 2 ≤ (4 * τ) ^ 2 := by
    nlinarith
  have hy_sq : y ^ 2 ≤ (2 * τ) ^ 2 := by
    nlinarith
  have hsum_sq : x ^ 2 + y ^ 2 ≤ 20 * τ ^ 2 := by
    nlinarith [hx_sq, hy_sq]
  have hW_part : W * (x ^ 2 + y ^ 2) ≤ W * (20 * τ ^ 2) := by
    exact mul_le_mul_of_nonneg_left hsum_sq hW0'
  have hlin_low : -(4 * τ) ≤ α * x + β * y := by
    have hαx : α * (-(4 * τ)) ≤ α * x :=
      mul_le_mul_of_nonneg_left hx_abs.1 hα0
    have hβy : β * (-(2 * τ)) ≤ β * y :=
      mul_le_mul_of_nonneg_left hy_abs.1 hβ0
    calc
      -(4 * τ) ≤ α * (-(4 * τ)) + β * (-(2 * τ)) := by
        nlinarith [hαβ, hα0, hα1, hβ0, hβ1, hτ]
      _ ≤ α * x + β * y := add_le_add hαx hβy
  have hlin_high : α * x + β * y ≤ 4 * τ := by
    have hαx : α * x ≤ α * (4 * τ) :=
      mul_le_mul_of_nonneg_left hx_abs.2 hα0
    have hβy : β * y ≤ β * (2 * τ) :=
      mul_le_mul_of_nonneg_left hy_abs.2 hβ0
    calc
      α * x + β * y ≤ α * (4 * τ) + β * (2 * τ) := add_le_add hαx hβy
      _ ≤ 4 * τ := by
        nlinarith [hαβ, hα0, hα1, hβ0, hβ1, hτ]
  have hlin_sq : (α * x + β * y) ^ 2 ≤ (4 * τ) ^ 2 := by
    nlinarith [hlin_low, hlin_high]
  have hlin_part : (α * x + β * y) ^ 2 ≤ 16 * τ ^ 2 := by
    nlinarith [hlin_sq]
  rw [localCost_sub_closedForm_eq ctx g]
  change
    (α ^ 2 + W) * x ^ 2 + 2 * (α * β) * (x * y) + (β ^ 2 + W) * y ^ 2 ≤
      20 * (W + 1) * τ ^ 2
  have hquad :
      (α ^ 2 + W) * x ^ 2 + 2 * (α * β) * (x * y) + (β ^ 2 + W) * y ^ 2 =
        W * (x ^ 2 + y ^ 2) + (α * x + β * y) ^ 2 := by
    ring
  rw [hquad]
  nlinarith [hW_part, hlin_part, hW0', hτ]

end LocalContext

end FastMLFE2.Theorems
