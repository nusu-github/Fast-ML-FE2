import FastMLFE2.Core.LocalEquation
import FastMLFE2.Core.ClosedForm
import FastMLFE2.Core.JacobiIteration
import FastMLFE2.Core.LocalSemantics
import FastMLFE2.Theorems.Solvability.Invertibility

namespace FastMLFE2.Theorems

open FastMLFE2.Core
open FastMLFE2.Assumptions
open FastMLFE2.Core.LocalContext

namespace LocalContext

variable {ι : Type*} [Fintype ι]

theorem normalMatrix_eq_of_alpha_zero (ctx : LocalContext ι) (hα : ctx.alphaCenter = 0) :
    ctx.normalMatrix = ![![ctx.totalWeight, 0], ![0, 1 + ctx.totalWeight]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LocalContext.normalMatrix, hα]

theorem normalMatrix_eq_of_alpha_one (ctx : LocalContext ι) (hα : ctx.alphaCenter = 1) :
    ctx.normalMatrix = ![![1 + ctx.totalWeight, 0], ![0, ctx.totalWeight]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LocalContext.normalMatrix, hα]

theorem rhs_eq_of_alpha_zero (ctx : LocalContext ι) (hα : ctx.alphaCenter = 0) :
    ctx.rhs = mkLocalUnknown ctx.foregroundSum (ctx.imageValue + ctx.backgroundSum) := by
  ext i; fin_cases i <;> simp [LocalContext.rhs, mkLocalUnknown, hα]

theorem rhs_eq_of_alpha_one (ctx : LocalContext ι) (hα : ctx.alphaCenter = 1) :
    ctx.rhs = mkLocalUnknown (ctx.imageValue + ctx.foregroundSum) ctx.backgroundSum := by
  ext i; fin_cases i <;> simp [LocalContext.rhs, mkLocalUnknown, hα]

omit [Fintype ι] in
theorem neighborWeight_eq_epsilonR_of_alpha_zero
    (ctx : LocalContext ι) (j : ι)
    (hα : ctx.alphaCenter = 0)
    (hαn : ∀ k, ctx.alphaNeighbor k = 0) :
    ctx.neighborWeight j = ctx.epsilonR := by
  simp [LocalContext.neighborWeight, hα, hαn j]

omit [Fintype ι] in
theorem neighborWeight_eq_epsilonR_of_alpha_one
    (ctx : LocalContext ι) (j : ι)
    (hα : ctx.alphaCenter = 1)
    (hαn : ∀ k, ctx.alphaNeighbor k = 1) :
    ctx.neighborWeight j = ctx.epsilonR := by
  simp [LocalContext.neighborWeight, hα, hαn j]

theorem totalWeight_eq_card_mul_epsilonR_of_alpha_zero
    (ctx : LocalContext ι)
    (hα : ctx.alphaCenter = 0)
    (hαn : ∀ k, ctx.alphaNeighbor k = 0) :
    ctx.totalWeight = (Fintype.card ι : ℝ) * ctx.epsilonR := by
  simp [LocalContext.totalWeight, neighborWeight_eq_epsilonR_of_alpha_zero ctx, hα, hαn]

theorem totalWeight_eq_card_mul_epsilonR_of_alpha_one
    (ctx : LocalContext ι)
    (hα : ctx.alphaCenter = 1)
    (hαn : ∀ k, ctx.alphaNeighbor k = 1) :
    ctx.totalWeight = (Fintype.card ι : ℝ) * ctx.epsilonR := by
  simp [LocalContext.totalWeight, neighborWeight_eq_epsilonR_of_alpha_one ctx, hα, hαn]

theorem foregroundSum_eq_epsilonR_mul_sum_of_alpha_one
    (ctx : LocalContext ι)
    (hα : ctx.alphaCenter = 1)
    (hαn : ∀ k, ctx.alphaNeighbor k = 1) :
    ctx.foregroundSum = ctx.epsilonR * ∑ j, ctx.fgNeighbor j := by
  simp [
    LocalContext.foregroundSum,
    neighborWeight_eq_epsilonR_of_alpha_one ctx,
    hα,
    hαn,
    Finset.mul_sum,
  ]

theorem backgroundSum_eq_epsilonR_mul_sum_of_alpha_zero
    (ctx : LocalContext ι)
    (hα : ctx.alphaCenter = 0)
    (hαn : ∀ k, ctx.alphaNeighbor k = 0) :
    ctx.backgroundSum = ctx.epsilonR * ∑ j, ctx.bgNeighbor j := by
  simp [
    LocalContext.backgroundSum,
    neighborWeight_eq_epsilonR_of_alpha_zero ctx,
    hα,
    hαn,
    Finset.mul_sum,
  ]

theorem foregroundMean_eq_average_of_alpha_one
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (hα : ctx.alphaCenter = 1)
    (hαn : ∀ k, ctx.alphaNeighbor k = 1) :
    ctx.foregroundMean = (∑ j, ctx.fgNeighbor j) / (Fintype.card ι : ℝ) := by
  rw [
    LocalContext.foregroundMean,
    foregroundSum_eq_epsilonR_mul_sum_of_alpha_one ctx hα hαn,
    totalWeight_eq_card_mul_epsilonR_of_alpha_one ctx hα hαn,
  ]
  have hε : ctx.epsilonR ≠ 0 := CoreMathAssumptions.epsilonPos.ne'
  haveI : Nonempty ι := CoreMathAssumptions.neighborNonempty ctx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hε, hcard]

theorem backgroundMean_eq_average_of_alpha_zero
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (hα : ctx.alphaCenter = 0)
    (hαn : ∀ k, ctx.alphaNeighbor k = 0) :
    ctx.backgroundMean = (∑ j, ctx.bgNeighbor j) / (Fintype.card ι : ℝ) := by
  rw [
    LocalContext.backgroundMean,
    backgroundSum_eq_epsilonR_mul_sum_of_alpha_zero ctx hα hαn,
    totalWeight_eq_card_mul_epsilonR_of_alpha_zero ctx hα hαn,
  ]
  have hε : ctx.epsilonR ≠ 0 := CoreMathAssumptions.epsilonPos.ne'
  haveI : Nonempty ι := CoreMathAssumptions.neighborNonempty ctx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hε, hcard]

omit [Fintype ι] in
theorem jacobiCrossTerm_eq_zero_of_alpha_zero
    (ctx : LocalContext ι) (hα : ctx.alphaCenter = 0) :
    jacobiCrossTerm ctx = 0 := by
  simp [jacobiCrossTerm, hα]

theorem jacobiStep_foreground_eq_of_alpha_zero
    (ctx : LocalContext ι) (g : LocalUnknown) (hα : ctx.alphaCenter = 0) :
    foreground (jacobiStep ctx g) = ctx.foregroundSum / ctx.totalWeight := by
  rw [_root_.FastMLFE2.Core.LocalContext.jacobiStep_foreground]
  rw [rhs_eq_of_alpha_zero ctx hα]
  simp [jacobiCrossTerm, jacobiDiagForeground, foreground, mkLocalUnknown, hα]

theorem jacobiStep_background_eq_of_alpha_zero
    (ctx : LocalContext ι) (g : LocalUnknown) (hα : ctx.alphaCenter = 0) :
    background (jacobiStep ctx g) =
      (ctx.imageValue + ctx.backgroundSum) / (1 + ctx.totalWeight) := by
  rw [_root_.FastMLFE2.Core.LocalContext.jacobiStep_background]
  rw [rhs_eq_of_alpha_zero ctx hα]
  simp [jacobiCrossTerm, jacobiDiagBackground, background, mkLocalUnknown, hα]

theorem jacobiStep_foreground_eq_zero_of_alpha_zero_of_foregroundSum_zero
    (ctx : LocalContext ι) (g : LocalUnknown)
    (hα : ctx.alphaCenter = 0)
    (hfg : ctx.foregroundSum = 0) :
    foreground (jacobiStep ctx g) = 0 := by
  rw [jacobiStep_foreground_eq_of_alpha_zero ctx g hα, hfg]
  simp

omit [Fintype ι] in
theorem jacobiCrossTerm_eq_zero_of_alpha_one
    (ctx : LocalContext ι) (hα : ctx.alphaCenter = 1) :
    jacobiCrossTerm ctx = 0 := by
  simp [jacobiCrossTerm, hα]

theorem jacobiStep_foreground_eq_of_alpha_one
    (ctx : LocalContext ι) (g : LocalUnknown) (hα : ctx.alphaCenter = 1) :
    foreground (jacobiStep ctx g) =
      (ctx.imageValue + ctx.foregroundSum) / (1 + ctx.totalWeight) := by
  rw [_root_.FastMLFE2.Core.LocalContext.jacobiStep_foreground]
  rw [rhs_eq_of_alpha_one ctx hα]
  simp [jacobiCrossTerm, jacobiDiagForeground, foreground, mkLocalUnknown, hα]

theorem jacobiStep_foreground_eq_binary_one_neighbor_sum
    (ctx : LocalContext ι) (g : LocalUnknown)
    (hα : ctx.alphaCenter = 1)
    (hαn : ∀ k, ctx.alphaNeighbor k = 1) :
    foreground (jacobiStep ctx g) =
      (ctx.imageValue + ctx.epsilonR * ∑ j, ctx.fgNeighbor j) /
        (1 + (Fintype.card ι : ℝ) * ctx.epsilonR) := by
  rw [
    jacobiStep_foreground_eq_of_alpha_one ctx g hα,
    foregroundSum_eq_epsilonR_mul_sum_of_alpha_one ctx hα hαn,
    totalWeight_eq_card_mul_epsilonR_of_alpha_one ctx hα hαn,
  ]

theorem jacobiStep_background_eq_of_alpha_one
    (ctx : LocalContext ι) (g : LocalUnknown) (hα : ctx.alphaCenter = 1) :
    background (jacobiStep ctx g) = ctx.backgroundSum / ctx.totalWeight := by
  rw [_root_.FastMLFE2.Core.LocalContext.jacobiStep_background]
  rw [rhs_eq_of_alpha_one ctx hα]
  simp [jacobiCrossTerm, jacobiDiagBackground, background, mkLocalUnknown, hα]

theorem jacobiStep_background_eq_zero_of_alpha_one_of_backgroundSum_zero
    (ctx : LocalContext ι) (g : LocalUnknown)
    (hα : ctx.alphaCenter = 1)
    (hbg : ctx.backgroundSum = 0) :
    background (jacobiStep ctx g) = 0 := by
  rw [jacobiStep_background_eq_of_alpha_one ctx g hα, hbg]
  simp

theorem jacobiStep_background_eq_binary_zero_neighbor_sum
    (ctx : LocalContext ι) (g : LocalUnknown)
    (hα : ctx.alphaCenter = 0)
    (hαn : ∀ k, ctx.alphaNeighbor k = 0) :
    background (jacobiStep ctx g) =
      (ctx.imageValue + ctx.epsilonR * ∑ j, ctx.bgNeighbor j) /
        (1 + (Fintype.card ι : ℝ) * ctx.epsilonR) := by
  rw [
    jacobiStep_background_eq_of_alpha_zero ctx g hα,
    backgroundSum_eq_epsilonR_mul_sum_of_alpha_zero ctx hα hαn,
    totalWeight_eq_card_mul_epsilonR_of_alpha_zero ctx hα hαn,
  ]

theorem closedFormDenom_eq_of_alpha_zero (ctx : LocalContext ι) (hα : ctx.alphaCenter = 0) :
    closedFormDenom ctx = ctx.totalWeight * (ctx.totalWeight + 1) := by
  simp [closedFormDenom, hα]

theorem closedFormDenom_eq_of_alpha_one (ctx : LocalContext ι) (hα : ctx.alphaCenter = 1) :
    closedFormDenom ctx = ctx.totalWeight * (ctx.totalWeight + 1) := by
  simp [closedFormDenom, hα]

private theorem totalWeight_add_one_ne_zero (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.totalWeight + 1 ≠ 0 := by linarith [totalWeight_pos ctx]

theorem closedFormSolution_eq_of_alpha_zero
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (hα : ctx.alphaCenter = 0) :
    closedFormSolution ctx =
      mkLocalUnknown
        (ctx.foregroundSum / ctx.totalWeight)
        ((ctx.imageValue + ctx.backgroundSum) / (1 + ctx.totalWeight)) := by
  have htw0 : ctx.totalWeight ≠ 0 := (totalWeight_pos ctx).ne'
  have htw1 : ctx.totalWeight + 1 ≠ 0 := totalWeight_add_one_ne_zero ctx
  have hsum0 : (∑ j, ctx.neighborWeight j) ≠ 0 := by
    simpa [LocalContext.totalWeight] using htw0
  have hsum1 : (∑ j, ctx.neighborWeight j) + 1 ≠ 0 := by
    simpa [LocalContext.totalWeight] using htw1
  ext i
  fin_cases i
  · suffices
      ((1 + ∑ j, ctx.neighborWeight j) *
          ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j) /
          ((∑ j, ctx.neighborWeight j) * (∑ j, ctx.neighborWeight j + 1)) =
        (∑ j, ctx.neighborWeight j * ctx.fgNeighbor j) / ∑ j, ctx.neighborWeight j by
      simpa [
        closedFormSolution, foreground, background, mkLocalUnknown, hα,
        closedFormDenom_eq_of_alpha_zero,
        rhs_eq_of_alpha_zero ctx hα,
        Fin.zero_eta, Fin.isValue,
        LocalContext.foregroundSum_eq_sum_neighborWeight_mul,
        LocalContext.totalWeight_eq_sum_neighborWeight,
        LocalContext.backgroundSum_eq_sum_neighborWeight_mul
      ]
    field_simp [hsum0, hsum1]; ring
  · suffices
      (∑ j, ctx.neighborWeight j) *
          (ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j) /
          ((∑ j, ctx.neighborWeight j) * (∑ j, ctx.neighborWeight j + 1)) =
        (ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j) /
          (1 + ∑ j, ctx.neighborWeight j) by
      simpa [
        closedFormSolution, foreground, background, mkLocalUnknown, hα,
        closedFormDenom_eq_of_alpha_zero,
        rhs_eq_of_alpha_zero ctx hα,
        Fin.mk_one, Fin.isValue,
        LocalContext.foregroundSum_eq_sum_neighborWeight_mul,
        LocalContext.totalWeight_eq_sum_neighborWeight,
        LocalContext.backgroundSum_eq_sum_neighborWeight_mul
      ]
    field_simp [hsum0, hsum1]
    have hs1' : 1 + ∑ j, ctx.neighborWeight j ≠ 0 := by
      rwa [add_comm] at hsum1
    have hmul :
        ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j =
          (ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j) * 1 :=
      (mul_one _).symm
    conv_lhs =>
      rw [hmul, ← div_self hs1']
    ring

theorem closedFormSolution_eq_of_alpha_one
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (hα : ctx.alphaCenter = 1) :
    closedFormSolution ctx =
      mkLocalUnknown
        ((ctx.imageValue + ctx.foregroundSum) / (1 + ctx.totalWeight))
        (ctx.backgroundSum / ctx.totalWeight) := by
  have htw0 : ctx.totalWeight ≠ 0 := (totalWeight_pos ctx).ne'
  have htw1 : ctx.totalWeight + 1 ≠ 0 := totalWeight_add_one_ne_zero ctx
  have hsum0 : (∑ j, ctx.neighborWeight j) ≠ 0 := by
    simpa [LocalContext.totalWeight] using htw0
  have hsum1 : (∑ j, ctx.neighborWeight j) + 1 ≠ 0 := by
    simpa [LocalContext.totalWeight] using htw1
  ext i
  fin_cases i
  · suffices
      (∑ j, ctx.neighborWeight j) *
          (ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j) /
          ((∑ j, ctx.neighborWeight j) * (∑ j, ctx.neighborWeight j + 1)) =
        (ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j) /
          (1 + ∑ j, ctx.neighborWeight j) by
      simpa [
        closedFormSolution, foreground, background, mkLocalUnknown, hα,
        closedFormDenom_eq_of_alpha_one,
        rhs_eq_of_alpha_one ctx hα,
        Fin.zero_eta, Fin.isValue,
        LocalContext.foregroundSum_eq_sum_neighborWeight_mul,
        LocalContext.totalWeight_eq_sum_neighborWeight,
        LocalContext.backgroundSum_eq_sum_neighborWeight_mul
      ]
    field_simp [hsum0, hsum1]
    have hs1' : 1 + ∑ j, ctx.neighborWeight j ≠ 0 := by
      rwa [add_comm] at hsum1
    have hmul :
        ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j =
          (ctx.imageValue + ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j) * 1 :=
      (mul_one _).symm
    conv_lhs =>
      rw [hmul, ← div_self hs1']
    ring
  · suffices
      ((1 + ∑ j, ctx.neighborWeight j) *
          ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j) /
          ((∑ j, ctx.neighborWeight j) * (∑ j, ctx.neighborWeight j + 1)) =
        (∑ j, ctx.neighborWeight j * ctx.bgNeighbor j) / ∑ j, ctx.neighborWeight j by
      simpa [
        closedFormSolution, foreground, background, mkLocalUnknown, hα,
        closedFormDenom_eq_of_alpha_one,
        rhs_eq_of_alpha_one ctx hα,
        Fin.mk_one, Fin.isValue,
        LocalContext.foregroundSum_eq_sum_neighborWeight_mul,
        LocalContext.totalWeight_eq_sum_neighborWeight,
        LocalContext.backgroundSum_eq_sum_neighborWeight_mul
      ]
    field_simp [hsum0, hsum1]; ring

example (ctx : LocalContext ι) (hα : ctx.alphaCenter = 0) :
    ctx.normalMatrix = ![![ctx.totalWeight, 0], ![0, 1 + ctx.totalWeight]] :=
  normalMatrix_eq_of_alpha_zero ctx hα

example (ctx : LocalContext ι) [CoreMathAssumptions ctx] (hα : ctx.alphaCenter = 0) :
    closedFormSolution ctx =
      mkLocalUnknown
        (ctx.foregroundSum / ctx.totalWeight)
        ((ctx.imageValue + ctx.backgroundSum) / (1 + ctx.totalWeight)) :=
  closedFormSolution_eq_of_alpha_zero ctx hα

example (ctx : LocalContext ι) (hα : ctx.alphaCenter = 1) :
    ctx.rhs = mkLocalUnknown (ctx.imageValue + ctx.foregroundSum) ctx.backgroundSum :=
  rhs_eq_of_alpha_one ctx hα

end LocalContext

end FastMLFE2.Theorems
