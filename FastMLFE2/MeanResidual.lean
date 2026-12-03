import FastMLFE2.LocalEquation

namespace FastMLFE2

/-!
# Spectral Conditioning, Sherman-Morrison Mean-Residual Form, and Binary-α Structure

Establishes the rank-1 spectral structure `M = s·I + u·uᵀ`, exact condition number
`κ₂(M) = 1 + q(α)/s`, the numerically fundamental Sherman-Morrison / mean-residual closed form
`F* = F̄ + α·r / D`, `B* = B̄ + (1 - α)·r / D` (with `D = s + q(α) ≥ 1/2`), exact factored
residual `r = α(I - F̄) + (1 - α)(I - B̄)`, compositing residual contraction, binary-α
degeneration, and the `O(τ)` error incurred by near-binary threshold proxies.
-/

namespace LocalContext

variable {ι : Type*} [Fintype ι]

/-! ### Rank-1 Spectral Decomposition and Condition Number -/

/-- Vector `u⊥ = [1 - α, -α]` orthogonal to `uVec α = [α, 1 - α]`. -/
def uOrth (α : ℝ) : LocalUnknown := ![1 - α, -α]

theorem dotProduct_uVec_uOrth (α : ℝ) : dotProduct (uVec α) (uOrth α) = 0 := by
  simp [uVec, uOrth, dotProduct, Fin.sum_univ_two]; ring

theorem normalMatrix_mulVec_uVec (ctx : LocalContext ι) :
    ctx.normalMatrix.mulVec (uVec ctx.alphaCenter) =
      ctx.weightedMeanDenom • uVec ctx.alphaCenter := by
  ext i; fin_cases i
  · simp [normalMatrix_mulVec_fg, uVec, foreground, background, weightedMeanDenom, qAlpha]; ring
  · simp [normalMatrix_mulVec_bg, uVec, foreground, background, weightedMeanDenom, qAlpha]; ring

theorem normalMatrix_mulVec_uOrth (ctx : LocalContext ι) :
    ctx.normalMatrix.mulVec (uOrth ctx.alphaCenter) =
      ctx.effWeight • uOrth ctx.alphaCenter := by
  ext i; fin_cases i
  · simp [normalMatrix_mulVec_fg, uOrth, foreground, background]; ring
  · simp [normalMatrix_mulVec_bg, uOrth, foreground, background]; ring

/-- Spectral (`ℓ₂`) condition number `κ₂(M) = λ_max / λ_min = (s + q(α)) / s`. -/
noncomputable def conditionNumber (ctx : LocalContext ι) : ℝ :=
  ctx.weightedMeanDenom / ctx.effWeight

theorem conditionNumber_eq (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.conditionNumber = 1 + qAlpha ctx.alphaCenter / ctx.effWeight := by
  have hs : ctx.effWeight ≠ 0 := ne_of_gt ctx.effWeight_pos
  simp only [conditionNumber, weightedMeanDenom]
  field_simp [hs]

theorem conditionNumber_bounds (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    1 + 1 / (2 * ctx.effWeight) ≤ ctx.conditionNumber ∧
      ctx.conditionNumber ≤ 1 + 1 / ctx.effWeight := by
  rw [ctx.conditionNumber_eq]
  have hs : 0 < ctx.effWeight := ctx.effWeight_pos
  constructor
  · have hq := half_le_qAlpha ctx.alphaCenter
    have hdiv : (1 : ℝ) / (2 * ctx.effWeight) ≤ qAlpha ctx.alphaCenter / ctx.effWeight := by
      rw [div_le_div_iff₀ (by positivity) hs]; nlinarith
    linarith
  · have hq := qAlpha_le_one h.alphaCenterMem.1 h.alphaCenterMem.2
    have hdiv : qAlpha ctx.alphaCenter / ctx.effWeight ≤ 1 / ctx.effWeight :=
      div_le_div_of_nonneg_right hq (le_of_lt hs)
    linarith

/-! ### Sherman-Morrison Mean-Residual Closed Form -/

/-- Image residual against the composited effective weighted means. -/
noncomputable def meanResidual (ctx : LocalContext ι) : ℝ :=
  ctx.imageValue - compose ctx.alphaCenter ctx.effForegroundMean ctx.effBackgroundMean

/-- Factored residual form `r = α(I - F̄) + (1 - α)(I - B̄)`, which vanishes bit-for-bit on
constant fields in floating-point arithmetic. -/
theorem meanResidual_eq_factored (ctx : LocalContext ι) :
    ctx.meanResidual =
      ctx.alphaCenter * (ctx.imageValue - ctx.effForegroundMean) +
        (1 - ctx.alphaCenter) * (ctx.imageValue - ctx.effBackgroundMean) := by
  simp only [meanResidual, compose]; ring

/-- Sherman-Morrison mean-residual update `(F̄ + α·r/D, B̄ + (1-α)·r/D)`. -/
noncomputable def meanResidualSolution (ctx : LocalContext ι) : LocalUnknown :=
  mkLocalUnknown
    (ctx.effForegroundMean + ctx.alphaCenter * ctx.meanResidual / ctx.weightedMeanDenom)
    (ctx.effBackgroundMean + (1 - ctx.alphaCenter) * ctx.meanResidual / ctx.weightedMeanDenom)

theorem meanResidualSolution_solvesNormalEquation (ctx : LocalContext ι)
    [CoreMathAssumptions ctx] :
    ctx.SolvesNormalEquation ctx.meanResidualSolution := by
  have hs : ctx.effWeight ≠ 0 := ne_of_gt ctx.effWeight_pos
  have hd : ctx.weightedMeanDenom ≠ 0 := ne_of_gt ctx.weightedMeanDenom_pos
  ext i; fin_cases i
  · change ctx.normalMatrix.mulVec ctx.meanResidualSolution 0 = foreground ctx.rhs
    rw [normalMatrix_mulVec_fg]
    simp only [meanResidualSolution, foreground_mkLocalUnknown, background_mkLocalUnknown]
    simp only [meanResidual, compose, effForegroundMean, effBackgroundMean, rhs, foreground,
      Matrix.cons_val_zero]
    field_simp [hs, hd]
    simp only [weightedMeanDenom, qAlpha]; ring
  · change ctx.normalMatrix.mulVec ctx.meanResidualSolution 1 = background ctx.rhs
    rw [normalMatrix_mulVec_bg]
    simp only [meanResidualSolution, foreground_mkLocalUnknown, background_mkLocalUnknown]
    simp only [meanResidual, compose, effForegroundMean, effBackgroundMean, rhs, background,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hs, hd]
    simp only [weightedMeanDenom, qAlpha]; ring

/-- The `2 × 2` closed-form inverse equals the cancellation-free Sherman-Morrison formula. -/
theorem closedFormSolution_eq_meanResidualSolution (ctx : LocalContext ι)
    [CoreMathAssumptions ctx] :
    ctx.closedFormSolution = ctx.meanResidualSolution :=
  ctx.solvesNormalEquation_unique
    ctx.closedFormSolution_solvesNormalEquation
    ctx.meanResidualSolution_solvesNormalEquation

theorem closedFormSolution_fg (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    foreground ctx.closedFormSolution =
      ctx.effForegroundMean + ctx.alphaCenter * ctx.meanResidual / ctx.weightedMeanDenom := by
  rw [ctx.closedFormSolution_eq_meanResidualSolution]; simp [meanResidualSolution]

theorem closedFormSolution_bg (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    background ctx.closedFormSolution =
      ctx.effBackgroundMean + (1 - ctx.alphaCenter) * ctx.meanResidual / ctx.weightedMeanDenom := by
  rw [ctx.closedFormSolution_eq_meanResidualSolution]; simp [meanResidualSolution]

/-! ### Convex-Hull Means, Constant-Field Invariance, and Uniform-in-s Bounds -/

theorem effForegroundMean_mem_Icc (ctx : LocalContext ι) [h : CoreMathAssumptions ctx]
    {lo hi : ℝ}
    (hnb : ∀ j, ctx.fgNeighbor j ∈ Set.Icc lo hi)
    (hpr : ctx.anchorWeight = 0 ∨ ctx.fgPrior ∈ Set.Icc lo hi) :
    ctx.effForegroundMean ∈ Set.Icc lo hi := by
  have hs : 0 < ctx.effWeight := ctx.effWeight_pos
  have hsum_lo : ctx.totalWeight * lo ≤ ctx.foregroundSum := by
    rw [totalWeight, Finset.sum_mul, foregroundSum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hnb j).1 (le_of_lt (ctx.neighborWeight_pos j))
  have hsum_hi : ctx.foregroundSum ≤ ctx.totalWeight * hi := by
    rw [totalWeight, Finset.sum_mul, foregroundSum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hnb j).2 (le_of_lt (ctx.neighborWeight_pos j))
  have hanc_lo : ctx.anchorWeight * lo ≤ ctx.anchorWeight * ctx.fgPrior := by
    rcases hpr with h0 | hm
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left hm.1 h.anchorNonneg
  have hanc_hi : ctx.anchorWeight * ctx.fgPrior ≤ ctx.anchorWeight * hi := by
    rcases hpr with h0 | hm
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left hm.2 h.anchorNonneg
  constructor
  · rw [effForegroundMean, le_div_iff₀ hs]; dsimp [effWeight, effForegroundSum]; linarith
  · rw [effForegroundMean, div_le_iff₀ hs]; dsimp [effWeight, effForegroundSum]; linarith

theorem effBackgroundMean_mem_Icc (ctx : LocalContext ι) [h : CoreMathAssumptions ctx]
    {lo hi : ℝ}
    (hnb : ∀ j, ctx.bgNeighbor j ∈ Set.Icc lo hi)
    (hpr : ctx.anchorWeight = 0 ∨ ctx.bgPrior ∈ Set.Icc lo hi) :
    ctx.effBackgroundMean ∈ Set.Icc lo hi := by
  have hs : 0 < ctx.effWeight := ctx.effWeight_pos
  have hsum_lo : ctx.totalWeight * lo ≤ ctx.backgroundSum := by
    rw [totalWeight, Finset.sum_mul, backgroundSum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hnb j).1 (le_of_lt (ctx.neighborWeight_pos j))
  have hsum_hi : ctx.backgroundSum ≤ ctx.totalWeight * hi := by
    rw [totalWeight, Finset.sum_mul, backgroundSum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hnb j).2 (le_of_lt (ctx.neighborWeight_pos j))
  have hanc_lo : ctx.anchorWeight * lo ≤ ctx.anchorWeight * ctx.bgPrior := by
    rcases hpr with h0 | hm
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left hm.1 h.anchorNonneg
  have hanc_hi : ctx.anchorWeight * ctx.bgPrior ≤ ctx.anchorWeight * hi := by
    rcases hpr with h0 | hm
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left hm.2 h.anchorNonneg
  constructor
  · rw [effBackgroundMean, le_div_iff₀ hs]; dsimp [effWeight, effBackgroundSum]; linarith
  · rw [effBackgroundMean, div_le_iff₀ hs]; dsimp [effWeight, effBackgroundSum]; linarith

/-- Constant-field exact fixed-point property: if `I = F_j = B_j = c` (and priors match or
`anchorWeight = 0`), then `meanResidual = 0` and `closedFormSolution = (c, c)`. -/
theorem closedFormSolution_const (ctx : LocalContext ι) [CoreMathAssumptions ctx] {c : ℝ}
    (hI : ctx.imageValue = c)
    (hF : ∀ j, ctx.fgNeighbor j = c) (hB : ∀ j, ctx.bgNeighbor j = c)
    (hFp : ctx.anchorWeight = 0 ∨ ctx.fgPrior = c)
    (hBp : ctx.anchorWeight = 0 ∨ ctx.bgPrior = c) :
    ctx.meanResidual = 0 ∧ ctx.closedFormSolution = mkLocalUnknown c c := by
  have hFm : ctx.effForegroundMean = c := by
    have hm := ctx.effForegroundMean_mem_Icc (lo := c) (hi := c)
      (fun j => ⟨le_of_eq (hF j).symm, le_of_eq (hF j)⟩)
      (hFp.imp id fun h => ⟨le_of_eq h.symm, le_of_eq h⟩)
    linarith [hm.1, hm.2]
  have hBm : ctx.effBackgroundMean = c := by
    have hm := ctx.effBackgroundMean_mem_Icc (lo := c) (hi := c)
      (fun j => ⟨le_of_eq (hB j).symm, le_of_eq (hB j)⟩)
      (hBp.imp id fun h => ⟨le_of_eq h.symm, le_of_eq h⟩)
    linarith [hm.1, hm.2]
  have hr : ctx.meanResidual = 0 := by
    rw [meanResidual_eq_factored, hI, hFm, hBm]; ring
  refine ⟨hr, ?_⟩
  rw [ctx.closedFormSolution_eq_meanResidualSolution]
  simp [meanResidualSolution, hFm, hBm, hr]

theorem abs_meanResidual_le_one (ctx : LocalContext ι) [h : CoreMathAssumptions ctx]
    (hI : ctx.imageValue ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ j, ctx.fgNeighbor j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ j, ctx.bgNeighbor j ∈ Set.Icc (0 : ℝ) 1)
    (hFp : ctx.anchorWeight = 0 ∨ ctx.fgPrior ∈ Set.Icc (0 : ℝ) 1)
    (hBp : ctx.anchorWeight = 0 ∨ ctx.bgPrior ∈ Set.Icc (0 : ℝ) 1) :
    |ctx.meanResidual| ≤ 1 := by
  have hFm := ctx.effForegroundMean_mem_Icc hF hFp
  have hBm := ctx.effBackgroundMean_mem_Icc hB hBp
  have ha0 := h.alphaCenterMem.1
  have ha1 := h.alphaCenterMem.2
  have hc0 : 0 ≤ compose ctx.alphaCenter ctx.effForegroundMean ctx.effBackgroundMean := by
    dsimp [compose]; nlinarith [hFm.1, hBm.1]
  have hc1 : compose ctx.alphaCenter ctx.effForegroundMean ctx.effBackgroundMean ≤ 1 := by
    dsimp [compose]; nlinarith [hFm.2, hBm.2]
  rw [meanResidual, abs_le]
  constructor <;> linarith [hI.1, hI.2]

/-- Uniform-in-`s` correction bounds: `|F* - F̄| ≤ 2 α |r|` and `|B* - B̄| ≤ 2 (1 - α) |r|`,
independent of `κ₂(M) = 1 + q(α)/s` even as `s → 0+`. -/
theorem abs_closedForm_sub_mean_le (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    |foreground ctx.closedFormSolution - ctx.effForegroundMean| ≤
        2 * ctx.alphaCenter * |ctx.meanResidual| ∧
    |background ctx.closedFormSolution - ctx.effBackgroundMean| ≤
        2 * (1 - ctx.alphaCenter) * |ctx.meanResidual| := by
  have hD : (1 : ℝ) / 2 ≤ ctx.weightedMeanDenom := ctx.half_le_weightedMeanDenom
  have hDpos : 0 < ctx.weightedMeanDenom := ctx.weightedMeanDenom_pos
  have ha0 := h.alphaCenterMem.1
  have ha1 := sub_nonneg.mpr h.alphaCenterMem.2
  constructor
  · rw [ctx.closedFormSolution_fg, add_sub_cancel_left, abs_div, abs_mul,
      abs_of_nonneg ha0, abs_of_pos hDpos, div_le_iff₀ hDpos]
    have hprod : 0 ≤ ctx.alphaCenter * |ctx.meanResidual| :=
      mul_nonneg ha0 (abs_nonneg ctx.meanResidual)
    nlinarith
  · rw [ctx.closedFormSolution_bg, add_sub_cancel_left, abs_div, abs_mul,
      abs_of_nonneg ha1, abs_of_pos hDpos, div_le_iff₀ hDpos]
    have hprod : 0 ≤ (1 - ctx.alphaCenter) * |ctx.meanResidual| :=
      mul_nonneg ha1 (abs_nonneg ctx.meanResidual)
    nlinarith

/-! ### Compositing Error and Residual Contraction -/

theorem abs_compose_sub_le (α f₁ b₁ f₂ b₂ : ℝ) :
    |compose α f₁ b₁ - compose α f₂ b₂| ≤ |α| * |f₁ - f₂| + |1 - α| * |b₁ - b₂| := by
  rw [compose_sub]
  calc |α * (f₁ - f₂) + (1 - α) * (b₁ - b₂)|
      ≤ |α * (f₁ - f₂)| + |(1 - α) * (b₁ - b₂)| := abs_add_le _ _
    _ = |α| * |f₁ - f₂| + |1 - α| * |b₁ - b₂| := by rw [abs_mul, abs_mul]

theorem abs_compose_sub_le_of_mem {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (f₁ b₁ f₂ b₂ : ℝ) :
    |compose α f₁ b₁ - compose α f₂ b₂| ≤ α * |f₁ - f₂| + (1 - α) * |b₁ - b₂| := by
  simpa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)] using
    abs_compose_sub_le α f₁ b₁ f₂ b₂

/-- Exact compositing residual at the closed-form solution: `compose(α, F*, B*) - I = -(s/D)·r`. -/
theorem compositingResidual_closedForm (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    compose ctx.alphaCenter (foreground ctx.closedFormSolution)
        (background ctx.closedFormSolution) - ctx.imageValue =
      -(ctx.effWeight / ctx.weightedMeanDenom) * ctx.meanResidual := by
  have hd : ctx.weightedMeanDenom ≠ 0 := ne_of_gt ctx.weightedMeanDenom_pos
  rw [ctx.closedFormSolution_fg, ctx.closedFormSolution_bg]
  simp only [compose, meanResidual]
  field_simp [hd]
  simp only [weightedMeanDenom, qAlpha]; ring

theorem abs_compositingResidual_closedForm_le (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    |compose ctx.alphaCenter (foreground ctx.closedFormSolution)
        (background ctx.closedFormSolution) - ctx.imageValue| ≤ |ctx.meanResidual| := by
  rw [ctx.compositingResidual_closedForm, abs_mul, abs_neg,
    abs_of_pos (div_pos ctx.effWeight_pos ctx.weightedMeanDenom_pos)]
  have hle : ctx.effWeight / ctx.weightedMeanDenom ≤ 1 := by
    rw [div_le_one ctx.weightedMeanDenom_pos]
    dsimp [weightedMeanDenom]; linarith [qAlpha_pos ctx.alphaCenter]
  nlinarith [abs_nonneg ctx.meanResidual]

/-! ### Binary-α Degeneration, Cost Decoupling, and Symmetric Near-Binary Proxy Error -/

/-- At `α = 0`, `normalMatrix` is diagonal `diag(s, 1 + s)` and `localCost` splits into
independent pure-foreground and pure-background quadratics. -/
theorem normalMatrix_alpha_zero (ctx : LocalContext ι) (h0 : ctx.alphaCenter = 0) :
    ctx.normalMatrix = ![![ctx.effWeight, 0], ![0, 1 + ctx.effWeight]] := by
  simp [normalMatrix, h0]

theorem normalMatrix_alpha_one (ctx : LocalContext ι) (h1 : ctx.alphaCenter = 1) :
    ctx.normalMatrix = ![![1 + ctx.effWeight, 0], ![0, ctx.effWeight]] := by
  simp [normalMatrix, h1]

theorem localCost_alpha_zero_decoupled (ctx : LocalContext ι) (h0 : ctx.alphaCenter = 0)
    (g : LocalUnknown) :
    ctx.localCost g =
      (∑ j, ctx.neighborWeight j * (foreground g - ctx.fgNeighbor j) ^ 2 +
        ctx.anchorWeight * (foreground g - ctx.fgPrior) ^ 2) +
      ((background g - ctx.imageValue) ^ 2 +
        ∑ j, ctx.neighborWeight j * (background g - ctx.bgNeighbor j) ^ 2 +
        ctx.anchorWeight * (background g - ctx.bgPrior) ^ 2) := by
  simp only [localCost, h0, compose_zero, mul_add, Finset.sum_add_distrib]; ring

theorem localCost_alpha_one_decoupled (ctx : LocalContext ι) (h1 : ctx.alphaCenter = 1)
    (g : LocalUnknown) :
    ctx.localCost g =
      ((foreground g - ctx.imageValue) ^ 2 +
        ∑ j, ctx.neighborWeight j * (foreground g - ctx.fgNeighbor j) ^ 2 +
        ctx.anchorWeight * (foreground g - ctx.fgPrior) ^ 2) +
      (∑ j, ctx.neighborWeight j * (background g - ctx.bgNeighbor j) ^ 2 +
        ctx.anchorWeight * (background g - ctx.bgPrior) ^ 2) := by
  simp only [localCost, h1, compose_one, mul_add, Finset.sum_add_distrib]; ring

theorem closedFormSolution_alpha_zero (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (h0 : ctx.alphaCenter = 0) :
    foreground ctx.closedFormSolution = ctx.effForegroundMean ∧
    background ctx.closedFormSolution =
      ctx.effBackgroundMean + (ctx.imageValue - ctx.effBackgroundMean) / (ctx.effWeight + 1) := by
  rw [ctx.closedFormSolution_fg, ctx.closedFormSolution_bg]
  simp [h0, meanResidual, compose, weightedMeanDenom, qAlpha]

theorem closedFormSolution_alpha_one (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (h1 : ctx.alphaCenter = 1) :
    foreground ctx.closedFormSolution =
      ctx.effForegroundMean + (ctx.imageValue - ctx.effForegroundMean) / (ctx.effWeight + 1) ∧
    background ctx.closedFormSolution = ctx.effBackgroundMean := by
  rw [ctx.closedFormSolution_fg, ctx.closedFormSolution_bg]
  simp [h1, meanResidual, compose, weightedMeanDenom, qAlpha]

private theorem nearBinary_coeff_bound {a s τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hτ : a ≤ τ) :
    |(1 - a) / (s + qAlpha a) - 1 / (s + 1)| ≤ 4 * τ := by
  have hD : (1 : ℝ) / 2 ≤ s + qAlpha a := by linarith [half_le_qAlpha a]
  have hDpos : 0 < s + qAlpha a := by linarith
  have hne1 : s + qAlpha a ≠ 0 := ne_of_gt hDpos
  have hne2 : s + 1 ≠ 0 := by linarith
  have heq :
      (1 - a) / (s + qAlpha a) - 1 / (s + 1) =
      a * (1 - s - 2 * a) / ((s + qAlpha a) * (s + 1)) := by
    field_simp [hne1, hne2]
    simp only [qAlpha]; ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg ha0,
    abs_of_pos (mul_pos hDpos (by linarith : 0 < s + 1)),
    div_le_iff₀ (mul_pos hDpos (by linarith : 0 < s + 1))]
  have habs : |1 - s - 2 * a| ≤ s + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have h1 : a * |1 - s - 2 * a| ≤ τ * (s + 1) :=
    (mul_le_mul_of_nonneg_left habs ha0).trans (mul_le_mul_of_nonneg_right hτ (by linarith))
  have h2 : (1 : ℝ) / 2 * (s + 1) ≤ (s + qAlpha a) * (s + 1) :=
    mul_le_mul_of_nonneg_right hD (by linarith)
  have hτ0 : 0 ≤ τ := le_trans ha0 hτ
  nlinarith

/-- Near-binary low-α proxy error: dropping the `α` correction and replacing `D` by `s + 1`
when `α ≤ τ` incurs at most `4 τ |r|` componentwise error. -/
theorem nearBinary_low_proxy_error (ctx : LocalContext ι) [h : CoreMathAssumptions ctx]
    {τ : ℝ} (hτ : ctx.alphaCenter ≤ τ) :
    |foreground ctx.closedFormSolution - ctx.effForegroundMean| ≤ 2 * τ * |ctx.meanResidual| ∧
    |background ctx.closedFormSolution -
        (ctx.effBackgroundMean + ctx.meanResidual / (ctx.effWeight + 1))| ≤
      4 * τ * |ctx.meanResidual| := by
  constructor
  · exact ctx.abs_closedForm_sub_mean_le.1.trans (by nlinarith [abs_nonneg ctx.meanResidual])
  · rw [ctx.closedFormSolution_bg]
    have hdiff :
        ctx.effBackgroundMean + (1 - ctx.alphaCenter) * ctx.meanResidual / ctx.weightedMeanDenom -
          (ctx.effBackgroundMean + ctx.meanResidual / (ctx.effWeight + 1)) =
        ((1 - ctx.alphaCenter) / ctx.weightedMeanDenom - 1 / (ctx.effWeight + 1)) *
          ctx.meanResidual := by ring
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (nearBinary_coeff_bound h.alphaCenterMem.1 h.alphaCenterMem.2 ctx.effWeight_pos hτ)
      (abs_nonneg _)

/-- Symmetric near-binary high-α proxy error: when `1 - α ≤ τ`, dropping the `1 - α` correction
and replacing `D` by `s + 1` incurs at most `4 τ |r|` componentwise error. -/
theorem nearBinary_high_proxy_error (ctx : LocalContext ι) [h : CoreMathAssumptions ctx]
    {τ : ℝ} (hτ : 1 - ctx.alphaCenter ≤ τ) :
    |foreground ctx.closedFormSolution -
        (ctx.effForegroundMean + ctx.meanResidual / (ctx.effWeight + 1))| ≤
      4 * τ * |ctx.meanResidual| ∧
    |background ctx.closedFormSolution - ctx.effBackgroundMean| ≤ 2 * τ * |ctx.meanResidual| := by
  have hq : qAlpha (1 - ctx.alphaCenter) = qAlpha ctx.alphaCenter := by
    simp only [qAlpha]; ring
  constructor
  · rw [ctx.closedFormSolution_fg]
    have hdiff :
        ctx.effForegroundMean + ctx.alphaCenter * ctx.meanResidual / ctx.weightedMeanDenom -
          (ctx.effForegroundMean + ctx.meanResidual / (ctx.effWeight + 1)) =
        ((1 - (1 - ctx.alphaCenter)) / (ctx.effWeight + qAlpha (1 - ctx.alphaCenter)) -
          1 / (ctx.effWeight + 1)) * ctx.meanResidual := by
      rw [hq]; simp only [weightedMeanDenom]; ring
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (nearBinary_coeff_bound (sub_nonneg.mpr h.alphaCenterMem.2)
        (by linarith [h.alphaCenterMem.1]) ctx.effWeight_pos hτ)
      (abs_nonneg _)
  · exact ctx.abs_closedForm_sub_mean_le.2.trans (by nlinarith [abs_nonneg ctx.meanResidual])

end LocalContext

end FastMLFE2
