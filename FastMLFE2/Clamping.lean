import FastMLFE2.MeanResidual

namespace FastMLFE2

/-!
# Clamping Geometry, Placement Pathologies, and Anchored Uniqueness Repair

Establishes:
- `clamp01` is non-expansive in `‖·‖_∞` and acts as the identity on `[0, 1]²`.
- Exact `[0, 1]` membership characterization for `closedFormSolution`, plus a concise 1-pixel
  counterexample showing boxed inputs `[0, 1]` do NOT guarantee boxed unclamped solutions.
- Clamp-placement non-equivalence: inside-clamped iteration ≠ end-clamped iteration.
- Inside-clamped fixed-point non-uniqueness at `α = 0` (`∀ f ∈ [0, 1], (f, 0)` is fixed),
  and its **anchored repair** (`anchorWeight > 0` collapses the continuum to `fgPrior`).
-/

/-! ### Local Clamping Properties -/

theorem clamp01Scalar_mem (x : ℝ) : clamp01Scalar x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [clamp01Scalar]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp01Scalar_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01Scalar x = x := by
  dsimp [clamp01Scalar]
  rw [min_eq_right h1, max_eq_right h0]

theorem clamp01Scalar_eq_self_iff (x : ℝ) :
    clamp01Scalar x = x ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro h; rw [← h]; exact clamp01Scalar_mem x
  · rintro ⟨h0, h1⟩; exact clamp01Scalar_eq_self h0 h1

theorem abs_clamp01Scalar_sub_le (x y : ℝ) :
    |clamp01Scalar x - clamp01Scalar y| ≤ |x - y| := by
  have hmin : |min (1 : ℝ) x - min 1 y| ≤ |x - y| := by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_left hy]; simp
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb]; simp
  exact (hmax _ _).trans hmin

/-- Infinity norm `max |F| |B|` on `LocalUnknown`. -/
def localInfNorm (g : LocalUnknown) : ℝ := max |foreground g| |background g|

theorem localInfNorm_nonneg (g : LocalUnknown) : 0 ≤ localInfNorm g :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem clamp01_nonexpansive (g₁ g₂ : LocalUnknown) :
    localInfNorm (clamp01 g₁ - clamp01 g₂) ≤ localInfNorm (g₁ - g₂) := by
  simp only [localInfNorm, foreground, background, Pi.sub_apply, clamp01, mkLocalUnknown,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact max_le_max (abs_clamp01Scalar_sub_le _ _) (abs_clamp01Scalar_sub_le _ _)

theorem clamp01_mem (g : LocalUnknown) :
    foreground (clamp01 g) ∈ Set.Icc (0 : ℝ) 1 ∧ background (clamp01 g) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨clamp01Scalar_mem _, clamp01Scalar_mem _⟩

theorem clamp01_eq_self_of_mem {g : LocalUnknown}
    (hf : foreground g ∈ Set.Icc (0 : ℝ) 1) (hb : background g ∈ Set.Icc (0 : ℝ) 1) :
    clamp01 g = g := by
  ext i; fin_cases i
  · change clamp01Scalar (foreground g) = foreground g
    exact clamp01Scalar_eq_self hf.1 hf.2
  · change clamp01Scalar (background g) = background g
    exact clamp01Scalar_eq_self hb.1 hb.2

/-! ### Exact Box-Membership Criterion and Overshoot Counterexample -/

namespace LocalContext

variable {ι : Type*} [Fintype ι]

/-- `closedFormSolution` lies in `[0, 1]²` iff the mean-residual corrections stay in `[0, 1]`. -/
theorem clamp01_closedFormSolution_eq_self_iff (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    clamp01 ctx.closedFormSolution = ctx.closedFormSolution ↔
      (ctx.effForegroundMean + ctx.alphaCenter * ctx.meanResidual / ctx.weightedMeanDenom ∈
          Set.Icc (0 : ℝ) 1 ∧
       ctx.effBackgroundMean + (1 - ctx.alphaCenter) * ctx.meanResidual / ctx.weightedMeanDenom ∈
          Set.Icc (0 : ℝ) 1) := by
  rw [← ctx.closedFormSolution_fg, ← ctx.closedFormSolution_bg]
  constructor
  · intro h
    have h0 : clamp01Scalar (foreground ctx.closedFormSolution) =
        foreground ctx.closedFormSolution := congrFun h 0
    have h1 : clamp01Scalar (background ctx.closedFormSolution) =
        background ctx.closedFormSolution := congrFun h 1
    exact ⟨(clamp01Scalar_eq_self_iff _).mp h0, (clamp01Scalar_eq_self_iff _).mp h1⟩
  · rintro ⟨hf, hb⟩; exact clamp01_eq_self_of_mem hf hb

end LocalContext

/-- Boxed inputs `[0, 1]` do NOT guarantee `closedFormSolution ∈ [0, 1]²`: with `α = 1/2`,
`I = 1`, `F_nb = 1/2`, `B_nb = 0`, `ε_r = 1/10`, `ω = 0`, we get `F* = 9/8 > 1`. -/
theorem closedForm_overshoot_counterexample :
    let ctx : LocalContext Unit := {
      alphaCenter := 1 / 2
      imageValue := 1
      alphaNeighbor := fun _ => 1 / 2
      fgNeighbor := fun _ => 1 / 2
      bgNeighbor := fun _ => 0
      epsilonR := 1 / 10
      omega := 0
    }
    CoreMathAssumptions ctx ∧ 1 < foreground ctx.closedFormSolution := by
  intro ctx
  have hA : CoreMathAssumptions ctx :=
    { epsilonRPos := by norm_num [ctx]
      omegaNonneg := by norm_num [ctx]
      anchorNonneg := by norm_num [ctx]
      alphaCenterMem := by norm_num [ctx]
      alphaNeighborMem := fun _ => by norm_num [ctx]
      nonemptyNeighbors := ⟨()⟩ }
  refine ⟨hA, ?_⟩
  rw [ctx.closedFormSolution_fg]
  norm_num [ctx, LocalContext.effForegroundMean, LocalContext.effBackgroundMean,
    LocalContext.effForegroundSum, LocalContext.effBackgroundSum, LocalContext.effWeight,
    LocalContext.totalWeight, LocalContext.foregroundSum, LocalContext.backgroundSum,
    LocalContext.neighborWeight, LocalContext.meanResidual, LocalContext.weightedMeanDenom,
    compose, qAlpha]

/-! ### One-Pixel Self-Loop Dynamics: Clamp Placement & Fixed-Point Non-Uniqueness -/

/-- Build a 1-pixel self-loop `LocalContext Unit` from state `g = (F, B)`. -/
def onePixelCtx (α I εr lam fPrior bPrior : ℝ) (g : LocalUnknown) : LocalContext Unit where
  alphaCenter := α
  imageValue := I
  alphaNeighbor := fun _ => α
  fgNeighbor := fun _ => foreground g
  bgNeighbor := fun _ => background g
  epsilonR := εr
  omega := 0
  anchorWeight := lam
  fgPrior := fPrior
  bgPrior := bPrior

/-- Unclamped one-pixel local-solve step. -/
noncomputable def rawOnePixelStep (α I εr lam fPrior bPrior : ℝ) (g : LocalUnknown) :
    LocalUnknown :=
  (onePixelCtx α I εr lam fPrior bPrior g).closedFormSolution

/-- Inside-clamped one-pixel step (paper-faithful projection inside every iteration). -/
noncomputable def insideClampedStep (α I εr lam fPrior bPrior : ℝ) (g : LocalUnknown) :
    LocalUnknown :=
  clamp01 (rawOnePixelStep α I εr lam fPrior bPrior g)

private theorem onePixelCtx_coreAssumptions {α I εr lam fPrior bPrior : ℝ} (g : LocalUnknown)
    (hε : 0 < εr) (hlam : 0 ≤ lam) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    CoreMathAssumptions (onePixelCtx α I εr lam fPrior bPrior g) :=
  { epsilonRPos := hε
    omegaNonneg := le_rfl
    anchorNonneg := hlam
    alphaCenterMem := hα
    alphaNeighborMem := fun _ => hα
    nonemptyNeighbors := ⟨()⟩ }

/-- End-clamped two-step iterate vs inside-clamped two-step iterate: they provably disagree. -/
theorem clampPlacement_inside_ne_end :
    let step := rawOnePixelStep (1 / 2) 1 (1 / 10) 0 0 0
    let cstep := insideClampedStep (1 / 2) 1 (1 / 10) 0 0 0
    let g₀ := mkLocalUnknown (1 / 2) 0
    cstep (cstep g₀) ≠ clamp01 (step (step g₀)) := by
  intro step cstep g₀ hEq
  have mkA : ∀ g, CoreMathAssumptions (onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 g) := fun g =>
    onePixelCtx_coreAssumptions g (by norm_num) le_rfl (by norm_num)
  have h1 : step g₀ = mkLocalUnknown (9 / 8) (5 / 8) := by
    haveI := mkA g₀
    ext i; fin_cases i
    · change foreground (onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 g₀).closedFormSolution = 9 / 8
      rw [(onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 g₀).closedFormSolution_fg]
      norm_num [onePixelCtx, g₀, LocalContext.effForegroundMean, LocalContext.effBackgroundMean,
        LocalContext.effForegroundSum, LocalContext.effBackgroundSum, LocalContext.effWeight,
        LocalContext.totalWeight, LocalContext.foregroundSum, LocalContext.backgroundSum,
        LocalContext.neighborWeight, LocalContext.meanResidual, LocalContext.weightedMeanDenom,
        compose, qAlpha]
    · change background (onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 g₀).closedFormSolution = 5 / 8
      rw [(onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 g₀).closedFormSolution_bg]
      norm_num [onePixelCtx, g₀, LocalContext.effForegroundMean, LocalContext.effBackgroundMean,
        LocalContext.effForegroundSum, LocalContext.effBackgroundSum, LocalContext.effWeight,
        LocalContext.totalWeight, LocalContext.foregroundSum, LocalContext.backgroundSum,
        LocalContext.neighborWeight, LocalContext.meanResidual, LocalContext.weightedMeanDenom,
        compose, qAlpha]
  have hc1 : cstep g₀ = mkLocalUnknown 1 (5 / 8) := by
    change clamp01 (step g₀) = mkLocalUnknown 1 (5 / 8)
    rw [h1]
    ext i; fin_cases i <;>
      norm_num [clamp01, clamp01Scalar, mkLocalUnknown, foreground, background]
  have hbg : background (cstep (cstep g₀)) = background (clamp01 (step (step g₀))) := congrFun hEq 1
  rw [hc1, h1] at hbg
  haveI := mkA (mkLocalUnknown 1 (5 / 8))
  haveI := mkA (mkLocalUnknown (9 / 8) (5 / 8))
  dsimp [cstep, insideClampedStep, step, rawOnePixelStep] at hbg
  simp only [clamp01, background_mkLocalUnknown] at hbg
  rw [(onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 (mkLocalUnknown 1 (5 / 8))).closedFormSolution_bg,
      (onePixelCtx (1 / 2) 1 (1 / 10) 0 0 0 (mkLocalUnknown (9 / 8) (5 / 8))).closedFormSolution_bg]
    at hbg
  norm_num [onePixelCtx, clamp01Scalar, LocalContext.effForegroundMean,
    LocalContext.effBackgroundMean, LocalContext.effForegroundSum, LocalContext.effBackgroundSum,
    LocalContext.effWeight, LocalContext.totalWeight, LocalContext.foregroundSum,
    LocalContext.backgroundSum, LocalContext.neighborWeight, LocalContext.meanResidual,
    LocalContext.weightedMeanDenom, compose, qAlpha] at hbg

/-- **Unanchored Fixed-Point Non-Uniqueness**: At `α = 0`, `I = 0`, `λ = 0`, EVERY `(f, 0)` with
`f ∈ [0, 1]` is a fixed point of `insideClampedStep`, so seed-independent global convergence
fails. -/
theorem unanchored_alpha_zero_fixedPoint_continuum {εr f : ℝ} (hε : 0 < εr)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    insideClampedStep 0 0 εr 0 0 0 (mkLocalUnknown f 0) = mkLocalUnknown f 0 := by
  let ctx := onePixelCtx 0 0 εr 0 0 0 (mkLocalUnknown f 0)
  haveI : CoreMathAssumptions ctx := onePixelCtx_coreAssumptions _ hε le_rfl (by norm_num)
  have h0 := ctx.closedFormSolution_alpha_zero rfl
  have hεne : εr ≠ 0 := ne_of_gt hε
  dsimp [insideClampedStep, rawOnePixelStep]
  ext i; fin_cases i
  · change clamp01Scalar (foreground ctx.closedFormSolution) = f
    rw [h0.1]
    simp [ctx, onePixelCtx, LocalContext.effForegroundMean, LocalContext.effForegroundSum,
      LocalContext.effWeight, LocalContext.totalWeight, LocalContext.foregroundSum,
      LocalContext.neighborWeight, hεne, clamp01Scalar_eq_self hf.1 hf.2]
  · change clamp01Scalar (background ctx.closedFormSolution) = 0
    rw [h0.2]
    simp [ctx, onePixelCtx, LocalContext.effBackgroundMean, LocalContext.effBackgroundSum,
      LocalContext.effWeight, LocalContext.totalWeight, LocalContext.backgroundSum,
      LocalContext.neighborWeight, clamp01Scalar]

/-- **Anchored Degeneracy Repair (Existence + Global `[0, 1]²` Uniqueness)**:
Adding any positive anchor `lam > 0` with `fPrior ∈ [0, 1]` collapses the entire fixed-point set
of `insideClampedStep 0 0 εr lam fPrior 0` to the unique point `(fPrior, 0)`. -/
theorem anchored_alpha_zero_fixedPoint_iff {εr lam fPrior : ℝ}
    (hε : 0 < εr) (hlam : 0 < lam) (hfp : fPrior ∈ Set.Icc (0 : ℝ) 1) (g : LocalUnknown) :
    insideClampedStep 0 0 εr lam fPrior 0 g = g ↔ g = mkLocalUnknown fPrior 0 := by
  have hden : 0 < εr + lam := by linarith
  have hden1 : 0 < εr + lam + 1 := by linarith
  constructor
  · intro hfix
    have hmem : foreground g ∈ Set.Icc (0 : ℝ) 1 ∧ background g ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hfix]; exact clamp01_mem _
    let ctx := onePixelCtx 0 0 εr lam fPrior 0 g
    haveI : CoreMathAssumptions ctx :=
      onePixelCtx_coreAssumptions g hε (le_of_lt hlam) (by norm_num)
    have h0 := ctx.closedFormSolution_alpha_zero rfl
    have hfg : clamp01Scalar (foreground ctx.closedFormSolution) = foreground g := congrFun hfix 0
    have hbg : clamp01Scalar (background ctx.closedFormSolution) = background g := congrFun hfix 1
    rw [h0.1] at hfg; rw [h0.2] at hbg
    have heffF : ctx.effForegroundMean = (εr * foreground g + lam * fPrior) / (εr + lam) := by
      simp [ctx, onePixelCtx, LocalContext.effForegroundMean, LocalContext.effForegroundSum,
        LocalContext.effWeight, LocalContext.totalWeight, LocalContext.foregroundSum,
        LocalContext.neighborWeight]
    have heffB : ctx.effBackgroundMean = (εr * background g) / (εr + lam) := by
      simp [ctx, onePixelCtx, LocalContext.effBackgroundMean, LocalContext.effBackgroundSum,
        LocalContext.effWeight, LocalContext.totalWeight, LocalContext.backgroundSum,
        LocalContext.neighborWeight]
    have hFmem : (εr * foreground g + lam * fPrior) / (εr + lam) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_div_iff₀ hden).mpr (by nlinarith [hmem.1.1, hfp.1]),
       (div_le_iff₀ hden).mpr (by nlinarith [hmem.1.2, hfp.2])⟩
    rw [heffF, clamp01Scalar_eq_self hFmem.1 hFmem.2, div_eq_iff (ne_of_gt hden)] at hfg
    have hFeq : foreground g = fPrior := by nlinarith
    have hBval :
        ctx.effBackgroundMean + (ctx.imageValue - ctx.effBackgroundMean) / (ctx.effWeight + 1) =
        (εr * background g) / (εr + lam + 1) := by
      have hW : ctx.effWeight = εr + lam := by
        simp [ctx, onePixelCtx, LocalContext.effWeight, LocalContext.totalWeight,
          LocalContext.neighborWeight]
      have hI : ctx.imageValue = 0 := rfl
      rw [heffB, hW, hI]
      field_simp [ne_of_gt hden, ne_of_gt hden1]; ring
    have hBmem : (εr * background g) / (εr + lam + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_div_iff₀ hden1).mpr (by nlinarith [hmem.2.1]),
       (div_le_iff₀ hden1).mpr (by nlinarith [hmem.2.2])⟩
    rw [hBval, clamp01Scalar_eq_self hBmem.1 hBmem.2, div_eq_iff (ne_of_gt hden1)] at hbg
    have hBeq : background g = 0 := by nlinarith
    ext i; fin_cases i
    · simpa [foreground] using hFeq
    · simpa [background] using hBeq
  · rintro rfl
    let ctx := onePixelCtx 0 0 εr lam fPrior 0 (mkLocalUnknown fPrior 0)
    haveI : CoreMathAssumptions ctx :=
      onePixelCtx_coreAssumptions _ hε (le_of_lt hlam) (by norm_num)
    have h0 := ctx.closedFormSolution_alpha_zero rfl
    dsimp [insideClampedStep, rawOnePixelStep]
    ext i; fin_cases i
    · change clamp01Scalar (foreground ctx.closedFormSolution) = fPrior
      rw [h0.1]
      have heffF : ctx.effForegroundMean = fPrior := by
        simp only [ctx, onePixelCtx, LocalContext.effForegroundMean, LocalContext.effForegroundSum,
          LocalContext.effWeight, LocalContext.totalWeight, LocalContext.foregroundSum,
          LocalContext.neighborWeight, foreground_mkLocalUnknown]
        simp only [Finset.univ_unique, Finset.sum_singleton, sub_self, abs_zero, mul_zero,
          add_zero]
        rw [← add_mul, mul_div_cancel_left₀ _ (ne_of_gt hden)]
      rw [heffF, clamp01Scalar_eq_self hfp.1 hfp.2]
    · change clamp01Scalar (background ctx.closedFormSolution) = 0
      rw [h0.2]
      have heffB : ctx.effBackgroundMean = 0 := by
        simp [ctx, onePixelCtx, LocalContext.effBackgroundMean, LocalContext.effBackgroundSum,
          LocalContext.backgroundSum]
      rw [heffB]; simp [ctx, onePixelCtx, clamp01Scalar]

end FastMLFE2
