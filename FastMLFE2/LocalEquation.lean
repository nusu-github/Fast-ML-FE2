import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace FastMLFE2

/-!
# Local Equation, Solvability, and Global Minimality

Unified local variational problem for Fast Multi-Level Foreground Estimation (Germer et al., 2020),
parameterized by an optional quadratic anchor weight `anchorWeight ≥ 0` (default `0`).

Main results:
- `det_normalMatrix_pos` / `isUnit_det_normalMatrix`: SPD invertibility under `CoreMathAssumptions`.
- `closedFormSolution_solvesNormalEquation` & `solvesNormalEquation_unique`: exact 2×2 solve.
- `isCostStationary_iff_solvesNormalEquation`: genuine `HasDerivAt` stationarity bridge.
- `localCost_sub_eq_quadForm` & `closedFormSolution_strict_global_minimizer`: strict convexity.
-/

abbrev LocalIdx := Fin 2

/-- A local unknown `(F_i^c, B_i^c)` for one pixel and one color channel. -/
abbrev LocalUnknown := LocalIdx → ℝ

/-- Construct a `LocalUnknown` from foreground and background scalars. -/
def mkLocalUnknown (foreground background : ℝ) : LocalUnknown := ![foreground, background]

/-- Foreground component `F`. -/
def foreground (g : LocalUnknown) : ℝ := g 0

/-- Background component `B`. -/
def background (g : LocalUnknown) : ℝ := g 1

/-- Single-channel alpha compositing `α·F + (1 - α)·B`. -/
def compose (α f b : ℝ) : ℝ := α * f + (1 - α) * b

/-- Compositing weight vector `[α, 1 - α]`. -/
def uVec (α : ℝ) : LocalUnknown := ![α, 1 - α]

/-- Squared Euclidean norm `q(α) = α² + (1 - α)²` of `uVec α`. -/
def qAlpha (α : ℝ) : ℝ := α ^ 2 + (1 - α) ^ 2

/-- Clamp a real scalar to `[0, 1]`. -/
def clamp01Scalar (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Componentwise clamp of a local unknown to `[0, 1]²`. -/
def clamp01 (g : LocalUnknown) : LocalUnknown :=
  mkLocalUnknown (clamp01Scalar (foreground g)) (clamp01Scalar (background g))

@[simp] theorem foreground_mkLocalUnknown (f b : ℝ) : foreground (mkLocalUnknown f b) = f := by
  simp [foreground, mkLocalUnknown]

@[simp] theorem background_mkLocalUnknown (f b : ℝ) : background (mkLocalUnknown f b) = b := by
  simp [background, mkLocalUnknown]

@[simp] theorem mkLocalUnknown_eta (g : LocalUnknown) :
    mkLocalUnknown (foreground g) (background g) = g := by
  ext i; fin_cases i <;> simp [mkLocalUnknown, foreground, background]

@[simp] theorem compose_zero (f b : ℝ) : compose 0 f b = b := by simp [compose]

@[simp] theorem compose_one (f b : ℝ) : compose 1 f b = f := by simp [compose]

@[simp] theorem compose_const (α c : ℝ) : compose α c c = c := by simp [compose]; ring

theorem compose_sub (α f₁ b₁ f₂ b₂ : ℝ) :
    compose α f₁ b₁ - compose α f₂ b₂ = α * (f₁ - f₂) + (1 - α) * (b₁ - b₂) := by
  simp [compose]; ring

theorem half_le_qAlpha (α : ℝ) : (1 : ℝ) / 2 ≤ qAlpha α := by
  have h : 0 ≤ (2 * α - 1) ^ 2 := sq_nonneg _
  dsimp [qAlpha]; linarith

theorem qAlpha_le_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : qAlpha α ≤ 1 := by
  have h : 0 ≤ α * (1 - α) := mul_nonneg h0 (sub_nonneg.mpr h1)
  dsimp [qAlpha]; linarith

theorem qAlpha_pos (α : ℝ) : 0 < qAlpha α := by
  linarith [half_le_qAlpha α]

/--
Local optimization context for one pixel and one channel.

Setting `anchorWeight = 0` (the default) gives the classical Germer et al. local problem;
setting `anchorWeight > 0` adds quadratic anchors `anchorWeight * ((F - fgPrior)² + (B - bgPrior)²)`
that repair inside-clamped binary-α fixed-point degeneracy.
-/
structure LocalContext (ι : Type*) where
  alphaCenter : ℝ
  imageValue : ℝ
  alphaNeighbor : ι → ℝ
  fgNeighbor : ι → ℝ
  bgNeighbor : ι → ℝ
  epsilonR : ℝ
  omega : ℝ
  anchorWeight : ℝ := 0
  fgPrior : ℝ := 0
  bgPrior : ℝ := 0

/-- Core mathematical assumptions guaranteeing SPD invertibility and well-posedness. -/
class CoreMathAssumptions {ι : Type*} (ctx : LocalContext ι) : Prop where
  epsilonRPos : 0 < ctx.epsilonR
  omegaNonneg : 0 ≤ ctx.omega
  anchorNonneg : 0 ≤ ctx.anchorWeight
  alphaCenterMem : ctx.alphaCenter ∈ Set.Icc (0 : ℝ) 1
  alphaNeighborMem : ∀ j, ctx.alphaNeighbor j ∈ Set.Icc (0 : ℝ) 1
  nonemptyNeighbors : Nonempty ι

namespace LocalContext

variable {ι : Type*} [Fintype ι]

/-- Neighbor regularization weight `w_j = ε_r + ω |α_i - α_j|`. -/
def neighborWeight (ctx : LocalContext ι) (j : ι) : ℝ :=
  ctx.epsilonR + ctx.omega * |ctx.alphaCenter - ctx.alphaNeighbor j|

/-- Total neighbor weight `W = ∑_j w_j`. -/
def totalWeight (ctx : LocalContext ι) : ℝ :=
  ∑ j, ctx.neighborWeight j

/-- Effective scalar diagonal weight `s = W + λ` (equals `W` when unanchored). -/
def effWeight (ctx : LocalContext ι) : ℝ :=
  ctx.totalWeight + ctx.anchorWeight

/-- Neighbor-weighted foreground sum `∑_j w_j F_j`. -/
def foregroundSum (ctx : LocalContext ι) : ℝ :=
  ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j

/-- Neighbor-weighted background sum `∑_j w_j B_j`. -/
def backgroundSum (ctx : LocalContext ι) : ℝ :=
  ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j

/-- Effective foreground sum including anchor prior. -/
def effForegroundSum (ctx : LocalContext ι) : ℝ :=
  ctx.foregroundSum + ctx.anchorWeight * ctx.fgPrior

/-- Effective background sum including anchor prior. -/
def effBackgroundSum (ctx : LocalContext ι) : ℝ :=
  ctx.backgroundSum + ctx.anchorWeight * ctx.bgPrior

/-- Normalized neighbor weight `λ_j = w_j / W`. -/
noncomputable def normalizedWeight (ctx : LocalContext ι) (j : ι) : ℝ :=
  ctx.neighborWeight j / ctx.totalWeight

/-- Weighted neighbor mean foreground `F̄ = (∑ w_j F_j) / W`. -/
noncomputable def foregroundMean (ctx : LocalContext ι) : ℝ :=
  ctx.foregroundSum / ctx.totalWeight

/-- Weighted neighbor mean background `B̄ = (∑ w_j B_j) / W`. -/
noncomputable def backgroundMean (ctx : LocalContext ι) : ℝ :=
  ctx.backgroundSum / ctx.totalWeight

/-- Effective weighted mean foreground `(∑ w_j F_j + λ F₀) / (W + λ)`. -/
noncomputable def effForegroundMean (ctx : LocalContext ι) : ℝ :=
  ctx.effForegroundSum / ctx.effWeight

/-- Effective weighted mean background `(∑ w_j B_j + λ B₀) / (W + λ)`. -/
noncomputable def effBackgroundMean (ctx : LocalContext ι) : ℝ :=
  ctx.effBackgroundSum / ctx.effWeight

/-- Sherman-Morrison denominator `D = s + q(α) = s + α² + (1 - α)² ≥ 1/2`. -/
def weightedMeanDenom (ctx : LocalContext ι) : ℝ :=
  ctx.effWeight + qAlpha ctx.alphaCenter

/-- Normal-matrix determinant `det(M) = s · (s + q(α))`. -/
def closedFormDenom (ctx : LocalContext ι) : ℝ :=
  ctx.effWeight * ctx.weightedMeanDenom

/-- Local quadratic cost function `E(F, B)`. -/
def localCost (ctx : LocalContext ι) (g : LocalUnknown) : ℝ :=
  (compose ctx.alphaCenter (foreground g) (background g) - ctx.imageValue) ^ 2 +
    ∑ j, ctx.neighborWeight j *
      ((foreground g - ctx.fgNeighbor j) ^ 2 + (background g - ctx.bgNeighbor j) ^ 2) +
    ctx.anchorWeight *
      ((foreground g - ctx.fgPrior) ^ 2 + (background g - ctx.bgPrior) ^ 2)

/-- The `2 × 2` symmetric normal matrix `M = s·I + u·uᵀ`. -/
def normalMatrix (ctx : LocalContext ι) : Matrix LocalIdx LocalIdx ℝ :=
  ![![ctx.alphaCenter ^ 2 + ctx.effWeight, ctx.alphaCenter * (1 - ctx.alphaCenter)],
    ![ctx.alphaCenter * (1 - ctx.alphaCenter), (1 - ctx.alphaCenter) ^ 2 + ctx.effWeight]]

/-- Right-hand side vector `b = I·u + [effForegroundSum, effBackgroundSum]ᵀ`. -/
def rhs (ctx : LocalContext ι) : LocalUnknown :=
  ![ctx.alphaCenter * ctx.imageValue + ctx.effForegroundSum,
    (1 - ctx.alphaCenter) * ctx.imageValue + ctx.effBackgroundSum]

/-- Closed-form `2 × 2` inverse solution `g* = M⁻¹ b`. -/
noncomputable def closedFormSolution (ctx : LocalContext ι) : LocalUnknown :=
  mkLocalUnknown
    ((((1 - ctx.alphaCenter) ^ 2 + ctx.effWeight) * foreground ctx.rhs -
        ctx.alphaCenter * (1 - ctx.alphaCenter) * background ctx.rhs) / ctx.closedFormDenom)
    (((-ctx.alphaCenter * (1 - ctx.alphaCenter)) * foreground ctx.rhs +
        (ctx.alphaCenter ^ 2 + ctx.effWeight) * background ctx.rhs) / ctx.closedFormDenom)

/-- Denotational normal-equation relation `M g = b`. -/
def SolvesNormalEquation (ctx : LocalContext ι) (g : LocalUnknown) : Prop :=
  ctx.normalMatrix.mulVec g = ctx.rhs

/-- First-order stationarity `∂E/∂F = 0` and `∂E/∂B = 0` via genuine `HasDerivAt`. -/
def IsCostStationary (ctx : LocalContext ι) (g : LocalUnknown) : Prop :=
  HasDerivAt (fun t => ctx.localCost (mkLocalUnknown (foreground g + t) (background g))) 0 0 ∧
  HasDerivAt (fun t => ctx.localCost (mkLocalUnknown (foreground g) (background g + t))) 0 0

/-! ### Positivity and Normalized Weights -/

omit [Fintype ι] in
theorem neighborWeight_pos (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] (j : ι) :
    0 < ctx.neighborWeight j := by
  have h1 : 0 ≤ ctx.omega * |ctx.alphaCenter - ctx.alphaNeighbor j| :=
    mul_nonneg h.omegaNonneg (abs_nonneg _)
  dsimp [neighborWeight]; linarith [h.epsilonRPos]

theorem totalWeight_pos (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    0 < ctx.totalWeight := by
  haveI : Nonempty ι := h.nonemptyNeighbors
  exact Finset.sum_pos (fun j _ => ctx.neighborWeight_pos j) Finset.univ_nonempty

theorem effWeight_pos (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    0 < ctx.effWeight := by
  dsimp [effWeight]; linarith [ctx.totalWeight_pos, h.anchorNonneg]

theorem half_le_weightedMeanDenom (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    (1 : ℝ) / 2 ≤ ctx.weightedMeanDenom := by
  dsimp [weightedMeanDenom]; linarith [ctx.effWeight_pos, half_le_qAlpha ctx.alphaCenter]

theorem weightedMeanDenom_pos (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    0 < ctx.weightedMeanDenom := by
  linarith [ctx.half_le_weightedMeanDenom]

theorem closedFormDenom_pos (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    0 < ctx.closedFormDenom :=
  mul_pos ctx.effWeight_pos ctx.weightedMeanDenom_pos

theorem effWeight_eq_totalWeight {ctx : LocalContext ι} (h : ctx.anchorWeight = 0) :
    ctx.effWeight = ctx.totalWeight := by
  simp [effWeight, h]

theorem effForegroundMean_eq_foregroundMean {ctx : LocalContext ι} (h : ctx.anchorWeight = 0) :
    ctx.effForegroundMean = ctx.foregroundMean := by
  simp [effForegroundMean, effForegroundSum, effWeight, foregroundMean, h]

theorem effBackgroundMean_eq_backgroundMean {ctx : LocalContext ι} (h : ctx.anchorWeight = 0) :
    ctx.effBackgroundMean = ctx.backgroundMean := by
  simp [effBackgroundMean, effBackgroundSum, effWeight, backgroundMean, h]

theorem normalizedWeight_nonneg (ctx : LocalContext ι) [CoreMathAssumptions ctx] (j : ι) :
    0 ≤ ctx.normalizedWeight j :=
  div_nonneg (le_of_lt (ctx.neighborWeight_pos j)) (le_of_lt ctx.totalWeight_pos)

theorem sum_normalizedWeight (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ∑ j, ctx.normalizedWeight j = 1 := by
  simp only [normalizedWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt ctx.totalWeight_pos)

theorem foregroundMean_eq_sum_normalized (ctx : LocalContext ι) :
    ctx.foregroundMean = ∑ j, ctx.normalizedWeight j * ctx.fgNeighbor j := by
  simp only [foregroundMean, foregroundSum, normalizedWeight, div_mul_eq_mul_div, ← Finset.sum_div]

theorem backgroundMean_eq_sum_normalized (ctx : LocalContext ι) :
    ctx.backgroundMean = ∑ j, ctx.normalizedWeight j * ctx.bgNeighbor j := by
  simp only [backgroundMean, backgroundSum, normalizedWeight, div_mul_eq_mul_div, ← Finset.sum_div]

/-! ### Normal Matrix Invertibility and Closed-Form Solve -/

theorem det_normalMatrix_eq (ctx : LocalContext ι) :
    ctx.normalMatrix.det = ctx.closedFormDenom := by
  simp [normalMatrix, Matrix.det_fin_two, closedFormDenom, weightedMeanDenom, qAlpha]
  ring

theorem det_normalMatrix_pos (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    0 < ctx.normalMatrix.det := by
  rw [ctx.det_normalMatrix_eq]; exact ctx.closedFormDenom_pos

theorem isUnit_det_normalMatrix (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    IsUnit ctx.normalMatrix.det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt ctx.det_normalMatrix_pos)

@[simp] theorem normalMatrix_mulVec_fg (ctx : LocalContext ι) (g : LocalUnknown) :
    ctx.normalMatrix.mulVec g 0 =
      (ctx.alphaCenter ^ 2 + ctx.effWeight) * foreground g +
        ctx.alphaCenter * (1 - ctx.alphaCenter) * background g := by
  simp [normalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, foreground, background]

@[simp] theorem normalMatrix_mulVec_bg (ctx : LocalContext ι) (g : LocalUnknown) :
    ctx.normalMatrix.mulVec g 1 =
      ctx.alphaCenter * (1 - ctx.alphaCenter) * foreground g +
        ((1 - ctx.alphaCenter) ^ 2 + ctx.effWeight) * background g := by
  simp [normalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, foreground, background]

theorem closedFormSolution_solvesNormalEquation (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.SolvesNormalEquation ctx.closedFormSolution := by
  have hd : ctx.closedFormDenom ≠ 0 := ne_of_gt ctx.closedFormDenom_pos
  ext i; fin_cases i
  · change ctx.normalMatrix.mulVec ctx.closedFormSolution 0 = foreground ctx.rhs
    rw [normalMatrix_mulVec_fg]
    simp only [closedFormSolution, foreground_mkLocalUnknown, background_mkLocalUnknown]
    simp only [rhs, foreground, background, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hd]
    simp only [closedFormDenom, weightedMeanDenom, qAlpha]
    ring
  · change ctx.normalMatrix.mulVec ctx.closedFormSolution 1 = background ctx.rhs
    rw [normalMatrix_mulVec_bg]
    simp only [closedFormSolution, foreground_mkLocalUnknown, background_mkLocalUnknown]
    simp only [rhs, foreground, background, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hd]
    simp only [closedFormDenom, weightedMeanDenom, qAlpha]
    ring

theorem solvesNormalEquation_unique (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    {g₁ g₂ : LocalUnknown}
    (h₁ : ctx.SolvesNormalEquation g₁) (h₂ : ctx.SolvesNormalEquation g₂) : g₁ = g₂ := by
  have hinv := Matrix.nonsing_inv_mul _ ctx.isUnit_det_normalMatrix
  calc g₁ = (1 : Matrix LocalIdx LocalIdx ℝ).mulVec g₁ := by simp
    _ = (ctx.normalMatrix⁻¹ * ctx.normalMatrix).mulVec g₁ := by rw [hinv]
    _ = ctx.normalMatrix⁻¹.mulVec (ctx.normalMatrix.mulVec g₁) := by rw [Matrix.mulVec_mulVec]
    _ = ctx.normalMatrix⁻¹.mulVec (ctx.normalMatrix.mulVec g₂) := by rw [h₁, h₂]
    _ = (ctx.normalMatrix⁻¹ * ctx.normalMatrix).mulVec g₂ := by rw [← Matrix.mulVec_mulVec]
    _ = (1 : Matrix LocalIdx LocalIdx ℝ).mulVec g₂ := by rw [hinv]
    _ = g₂ := by simp

theorem closedFormSolution_eq_matrix_inv (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.closedFormSolution = ctx.normalMatrix⁻¹.mulVec ctx.rhs := by
  apply ctx.solvesNormalEquation_unique ctx.closedFormSolution_solvesNormalEquation
  simp [SolvesNormalEquation, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ctx.isUnit_det_normalMatrix]

/-! ### Cost-to-Normal-Equation Stationarity Bridge -/

private theorem localCost_fg_quadratic (ctx : LocalContext ι) (g : LocalUnknown) (t : ℝ) :
    ctx.localCost (mkLocalUnknown (foreground g + t) (background g)) =
      ctx.localCost g +
        2 * (ctx.normalMatrix.mulVec g 0 - foreground ctx.rhs) * t +
        (ctx.alphaCenter ^ 2 + ctx.effWeight) * t ^ 2 := by
  simp only [localCost, compose, foreground_mkLocalUnknown, background_mkLocalUnknown,
    normalMatrix_mulVec_fg]
  simp only [rhs, foreground, background, Matrix.cons_val_zero, effWeight, effForegroundSum,
    totalWeight, foregroundSum]
  have hsum :
      ∑ j, ctx.neighborWeight j *
          ((g 0 + t - ctx.fgNeighbor j) ^ 2 + (g 1 - ctx.bgNeighbor j) ^ 2) =
      ∑ j, ctx.neighborWeight j * ((g 0 - ctx.fgNeighbor j) ^ 2 + (g 1 - ctx.bgNeighbor j) ^ 2) +
        2 * ((∑ j, ctx.neighborWeight j) * g 0 -
          ∑ j, ctx.neighborWeight j * ctx.fgNeighbor j) * t +
        (∑ j, ctx.neighborWeight j) * t ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]; ring

private theorem localCost_bg_quadratic (ctx : LocalContext ι) (g : LocalUnknown) (t : ℝ) :
    ctx.localCost (mkLocalUnknown (foreground g) (background g + t)) =
      ctx.localCost g +
        2 * (ctx.normalMatrix.mulVec g 1 - background ctx.rhs) * t +
        ((1 - ctx.alphaCenter) ^ 2 + ctx.effWeight) * t ^ 2 := by
  simp only [localCost, compose, foreground_mkLocalUnknown, background_mkLocalUnknown,
    normalMatrix_mulVec_bg]
  simp only [rhs, foreground, background, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    effWeight, effBackgroundSum, totalWeight, backgroundSum]
  have hsum :
      ∑ j, ctx.neighborWeight j *
          ((g 0 - ctx.fgNeighbor j) ^ 2 + (g 1 + t - ctx.bgNeighbor j) ^ 2) =
      ∑ j, ctx.neighborWeight j * ((g 0 - ctx.fgNeighbor j) ^ 2 + (g 1 - ctx.bgNeighbor j) ^ 2) +
        2 * ((∑ j, ctx.neighborWeight j) * g 1 -
          ∑ j, ctx.neighborWeight j * ctx.bgNeighbor j) * t +
        (∑ j, ctx.neighborWeight j) * t ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]; ring

private theorem hasDerivAt_quadratic_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c₀ + c₁ * t) (0 + c₁ * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)
  have h2 : HasDerivAt (fun t : ℝ => c₂ * t ^ 2) (c₂ * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂
  have h3 := h1.add h2
  convert h3 using 1; ring

theorem isCostStationary_iff_solvesNormalEquation (ctx : LocalContext ι) (g : LocalUnknown) :
    ctx.IsCostStationary g ↔ ctx.SolvesNormalEquation g := by
  have hfg : HasDerivAt
      (fun t => ctx.localCost (mkLocalUnknown (foreground g + t) (background g)))
      (2 * (ctx.normalMatrix.mulVec g 0 - foreground ctx.rhs)) 0 := by
    simpa [localCost_fg_quadratic] using
      hasDerivAt_quadratic_zero (ctx.localCost g)
        (2 * (ctx.normalMatrix.mulVec g 0 - foreground ctx.rhs))
        (ctx.alphaCenter ^ 2 + ctx.effWeight)
  have hbg : HasDerivAt
      (fun t => ctx.localCost (mkLocalUnknown (foreground g) (background g + t)))
      (2 * (ctx.normalMatrix.mulVec g 1 - background ctx.rhs)) 0 := by
    simpa [localCost_bg_quadratic] using
      hasDerivAt_quadratic_zero (ctx.localCost g)
        (2 * (ctx.normalMatrix.mulVec g 1 - background ctx.rhs))
        ((1 - ctx.alphaCenter) ^ 2 + ctx.effWeight)
  constructor
  · rintro ⟨hd0, hd1⟩
    have e0 : 2 * (ctx.normalMatrix.mulVec g 0 - foreground ctx.rhs) = 0 := hfg.unique hd0
    have e1 : 2 * (ctx.normalMatrix.mulVec g 1 - background ctx.rhs) = 0 := hbg.unique hd1
    ext i; fin_cases i
    · change ctx.normalMatrix.mulVec g 0 = foreground ctx.rhs; linarith
    · change ctx.normalMatrix.mulVec g 1 = background ctx.rhs; linarith
  · intro hsol
    refine ⟨?_, ?_⟩
    · have e0 : ctx.normalMatrix.mulVec g 0 = foreground ctx.rhs := congrFun hsol 0
      simpa [e0] using hfg
    · have e1 : ctx.normalMatrix.mulVec g 1 = background ctx.rhs := congrFun hsol 1
      simpa [e1] using hbg

/-! ### Strict Global Minimality -/

/-- Quadratic form `vᵀ M v = (α v₀ + (1-α) v₁)² + s (v₀² + v₁²)`. -/
theorem normalMatrix_quadForm (ctx : LocalContext ι) (v : LocalUnknown) :
    dotProduct v (ctx.normalMatrix.mulVec v) =
      (ctx.alphaCenter * foreground v + (1 - ctx.alphaCenter) * background v) ^ 2 +
        ctx.effWeight * (foreground v ^ 2 + background v ^ 2) := by
  simp [dotProduct, Fin.sum_univ_two, normalMatrix_mulVec_fg, normalMatrix_mulVec_bg,
    foreground, background]
  ring

theorem normalMatrix_quadForm_pos (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    {v : LocalUnknown} (hv : v ≠ 0) :
    0 < dotProduct v (ctx.normalMatrix.mulVec v) := by
  rw [ctx.normalMatrix_quadForm]
  have hsq : 0 ≤ (ctx.alphaCenter * foreground v + (1 - ctx.alphaCenter) * background v) ^ 2 :=
    sq_nonneg _
  have hne : foreground v ^ 2 + background v ^ 2 > 0 := by
    by_contra hle
    push_neg at hle
    have hf : foreground v = 0 := by nlinarith [sq_nonneg (foreground v), sq_nonneg (background v)]
    have hb : background v = 0 := by nlinarith [sq_nonneg (foreground v), sq_nonneg (background v)]
    apply hv; ext i; fin_cases i <;> [exact hf; exact hb]
  linarith [mul_pos ctx.effWeight_pos hne]

/-- Exact second-order expansion around any normal-equation solution `g*`. -/
theorem localCost_sub_eq_quadForm (ctx : LocalContext ι) {gStar : LocalUnknown}
    (hsol : ctx.SolvesNormalEquation gStar) (g : LocalUnknown) :
    ctx.localCost g - ctx.localCost gStar =
      dotProduct (g - gStar) (ctx.normalMatrix.mulVec (g - gStar)) := by
  have e0 : ctx.normalMatrix.mulVec gStar 0 = foreground ctx.rhs := congrFun hsol 0
  have e1 : ctx.normalMatrix.mulVec gStar 1 = background ctx.rhs := congrFun hsol 1
  rw [ctx.normalMatrix_quadForm]
  have hsum :
      ∑ j, ctx.neighborWeight j *
          ((foreground g - ctx.fgNeighbor j) ^ 2 + (background g - ctx.bgNeighbor j) ^ 2) -
        ∑ j, ctx.neighborWeight j *
          ((foreground gStar - ctx.fgNeighbor j) ^ 2 + (background gStar - ctx.bgNeighbor j) ^ 2) =
      ctx.totalWeight *
          ((foreground g - foreground gStar) ^ 2 + (background g - background gStar) ^ 2) +
        2 * (foreground g - foreground gStar) *
          (ctx.totalWeight * foreground gStar - ctx.foregroundSum) +
        2 * (background g - background gStar) *
          (ctx.totalWeight * background gStar - ctx.backgroundSum) := by
    rw [← Finset.sum_sub_distrib]
    simp only [totalWeight, foregroundSum, backgroundSum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [localCost, compose, foreground, background, Pi.sub_apply, effWeight] at hsum ⊢
  simp only [normalMatrix_mulVec_fg, normalMatrix_mulVec_bg, rhs, foreground, background,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, effWeight,
    effForegroundSum, effBackgroundSum] at e0 e1
  have hdiff :
      (ctx.alphaCenter * g 0 + (1 - ctx.alphaCenter) * g 1 - ctx.imageValue) ^ 2 -
        (ctx.alphaCenter * gStar 0 + (1 - ctx.alphaCenter) * gStar 1 - ctx.imageValue) ^ 2 +
      (∑ j, ctx.neighborWeight j * ((g 0 - ctx.fgNeighbor j) ^ 2 + (g 1 - ctx.bgNeighbor j) ^ 2) -
        ∑ j, ctx.neighborWeight j *
          ((gStar 0 - ctx.fgNeighbor j) ^ 2 + (gStar 1 - ctx.bgNeighbor j) ^ 2)) +
      (ctx.anchorWeight * ((g 0 - ctx.fgPrior) ^ 2 + (g 1 - ctx.bgPrior) ^ 2) -
        ctx.anchorWeight * ((gStar 0 - ctx.fgPrior) ^ 2 + (gStar 1 - ctx.bgPrior) ^ 2)) =
      (ctx.alphaCenter * (g 0 - gStar 0) + (1 - ctx.alphaCenter) * (g 1 - gStar 1)) ^ 2 +
        (ctx.totalWeight + ctx.anchorWeight) * ((g 0 - gStar 0) ^ 2 + (g 1 - gStar 1) ^ 2) := by
    rw [hsum]
    linear_combination 2 * (g 0 - gStar 0) * e0 + 2 * (g 1 - gStar 1) * e1
  linarith

theorem closedFormSolution_global_minimizer (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (g : LocalUnknown) :
    ctx.localCost ctx.closedFormSolution ≤ ctx.localCost g := by
  by_cases h : g = ctx.closedFormSolution
  · simp [h]
  · have hpos := ctx.normalMatrix_quadForm_pos (sub_ne_zero.mpr h)
    linarith [ctx.localCost_sub_eq_quadForm ctx.closedFormSolution_solvesNormalEquation g]

theorem closedFormSolution_strict_global_minimizer (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    {g : LocalUnknown} (hg : g ≠ ctx.closedFormSolution) :
    ctx.localCost ctx.closedFormSolution < ctx.localCost g := by
  have hpos := ctx.normalMatrix_quadForm_pos (sub_ne_zero.mpr hg)
  linarith [ctx.localCost_sub_eq_quadForm ctx.closedFormSolution_solvesNormalEquation g]

end LocalContext

end FastMLFE2
