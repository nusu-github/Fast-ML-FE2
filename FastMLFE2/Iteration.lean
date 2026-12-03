import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import FastMLFE2.Clamping

namespace FastMLFE2

/-!
# Local Jacobi Contraction, Relaxation Bounds, and Perturbed-Iteration Stability

Establishes:
- Per-pixel `2 × 2` Jacobi iteration, spectral radius `ρ_J = α(1-α)/√((s+α²)(s+(1-α)²)) < 1`.
- Exact 2-step `‖·‖_∞` contraction `localInfNorm (J² g₁ - J² g₂) = ρ_J² · localInfNorm (g₁ - g₂)`.
- Geometric bleed-through decay and logarithmic iteration budget `E₀ q^k ≤ η`.
- Sharp relaxation contraction window `0 < r < 2 / (1 + q)`.
- General metric **perturbed contraction bound** `dist (P^[n] x) (T^[n] x) ≤ ε / (1 - ρ)`,
  directly connecting single-step IEEE 754 rounding error to multi-iteration accuracy.
-/

namespace LocalContext

variable {ι : Type*} [Fintype ι]

/-- Diagonal foreground entry `α² + s` of `normalMatrix`. -/
def jacobiDiagFg (ctx : LocalContext ι) : ℝ := ctx.alphaCenter ^ 2 + ctx.effWeight

/-- Diagonal background entry `(1 - α)² + s` of `normalMatrix`. -/
def jacobiDiagBg (ctx : LocalContext ι) : ℝ := (1 - ctx.alphaCenter) ^ 2 + ctx.effWeight

/-- Off-diagonal coupling `α(1 - α)` of `normalMatrix`. -/
def jacobiCross (ctx : LocalContext ι) : ℝ := ctx.alphaCenter * (1 - ctx.alphaCenter)

/-- One `2 × 2` local Jacobi update `D⁻¹(b - (L + U)g)`. -/
noncomputable def jacobiStep (ctx : LocalContext ι) (g : LocalUnknown) : LocalUnknown :=
  mkLocalUnknown
    ((foreground ctx.rhs - ctx.jacobiCross * background g) / ctx.jacobiDiagFg)
    ((background ctx.rhs - ctx.jacobiCross * foreground g) / ctx.jacobiDiagBg)

/-- Spectral radius `ρ_J = α(1 - α) / √((α² + s)((1 - α)² + s))` of the local Jacobi matrix. -/
noncomputable def jacobiSpectralRadius (ctx : LocalContext ι) : ℝ :=
  ctx.jacobiCross / Real.sqrt (ctx.jacobiDiagFg * ctx.jacobiDiagBg)

theorem jacobiDiagFg_pos (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    0 < ctx.jacobiDiagFg := by
  dsimp [jacobiDiagFg]; linarith [sq_nonneg ctx.alphaCenter, ctx.effWeight_pos]

theorem jacobiDiagBg_pos (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    0 < ctx.jacobiDiagBg := by
  dsimp [jacobiDiagBg]; linarith [sq_nonneg (1 - ctx.alphaCenter), ctx.effWeight_pos]

omit [Fintype ι] in
theorem jacobiCross_nonneg (ctx : LocalContext ι) [h : CoreMathAssumptions ctx] :
    0 ≤ ctx.jacobiCross :=
  mul_nonneg h.alphaCenterMem.1 (sub_nonneg.mpr h.alphaCenterMem.2)

theorem jacobiCross_sq_lt_diag_mul (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.jacobiCross ^ 2 < ctx.jacobiDiagFg * ctx.jacobiDiagBg := by
  have hdet : ctx.jacobiDiagFg * ctx.jacobiDiagBg - ctx.jacobiCross ^ 2 = ctx.closedFormDenom := by
    simp only [jacobiDiagFg, jacobiDiagBg, jacobiCross, closedFormDenom, weightedMeanDenom, qAlpha]
    ring
  linarith [ctx.closedFormDenom_pos]

theorem jacobiSpectralRadius_nonneg (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    0 ≤ ctx.jacobiSpectralRadius :=
  div_nonneg ctx.jacobiCross_nonneg (Real.sqrt_nonneg _)

theorem jacobiSpectralRadius_sq (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.jacobiSpectralRadius ^ 2 =
      ctx.jacobiCross ^ 2 / (ctx.jacobiDiagFg * ctx.jacobiDiagBg) := by
  rw [jacobiSpectralRadius, div_pow, Real.sq_sqrt (le_of_lt (mul_pos ctx.jacobiDiagFg_pos
    ctx.jacobiDiagBg_pos))]

theorem jacobiSpectralRadius_lt_one (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.jacobiSpectralRadius < 1 := by
  have hprod : 0 < ctx.jacobiDiagFg * ctx.jacobiDiagBg :=
    mul_pos ctx.jacobiDiagFg_pos ctx.jacobiDiagBg_pos
  have hsqrt : 0 < Real.sqrt (ctx.jacobiDiagFg * ctx.jacobiDiagBg) := Real.sqrt_pos.mpr hprod
  rw [jacobiSpectralRadius, div_lt_one hsqrt]
  have hlt := ctx.jacobiCross_sq_lt_diag_mul
  have hsq : ctx.jacobiCross ^ 2 < (Real.sqrt (ctx.jacobiDiagFg * ctx.jacobiDiagBg)) ^ 2 := by
    rwa [Real.sq_sqrt (le_of_lt hprod)]
  nlinarith [ctx.jacobiCross_nonneg]

theorem jacobiSpectralRadius_binary (ctx : LocalContext ι)
    (hbin : ctx.alphaCenter = 0 ∨ ctx.alphaCenter = 1) :
    ctx.jacobiSpectralRadius = 0 := by
  rcases hbin with h0 | h1
  · simp [jacobiSpectralRadius, jacobiCross, h0]
  · simp [jacobiSpectralRadius, jacobiCross, h1]

theorem jacobiStep_closedFormSolution (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    ctx.jacobiStep ctx.closedFormSolution = ctx.closedFormSolution := by
  have hsol := ctx.closedFormSolution_solvesNormalEquation
  have e0 : ctx.normalMatrix.mulVec ctx.closedFormSolution 0 = foreground ctx.rhs := congrFun hsol 0
  have e1 : ctx.normalMatrix.mulVec ctx.closedFormSolution 1 = background ctx.rhs := congrFun hsol 1
  simp only [normalMatrix_mulVec_fg, normalMatrix_mulVec_bg] at e0 e1
  have hdf : ctx.jacobiDiagFg ≠ 0 := ne_of_gt ctx.jacobiDiagFg_pos
  have hdb : ctx.jacobiDiagBg ≠ 0 := ne_of_gt ctx.jacobiDiagBg_pos
  ext i; fin_cases i
  · change (foreground ctx.rhs - ctx.jacobiCross * background ctx.closedFormSolution) /
        ctx.jacobiDiagFg = foreground ctx.closedFormSolution
    rw [div_eq_iff hdf]; dsimp [jacobiDiagFg, jacobiCross]; linarith
  · change (background ctx.rhs - ctx.jacobiCross * foreground ctx.closedFormSolution) /
        ctx.jacobiDiagBg = background ctx.closedFormSolution
    rw [div_eq_iff hdb]; dsimp [jacobiDiagBg, jacobiCross]; linarith

/-- Exact paired two-step contraction: `J²` scales `‖g₁ - g₂‖_∞` by exactly `ρ_J² < 1`. -/
theorem jacobiStep_two_contraction (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (g₁ g₂ : LocalUnknown) :
    localInfNorm (ctx.jacobiStep (ctx.jacobiStep g₁) - ctx.jacobiStep (ctx.jacobiStep g₂)) =
      ctx.jacobiSpectralRadius ^ 2 * localInfNorm (g₁ - g₂) := by
  have hρ2 : 0 ≤ ctx.jacobiSpectralRadius ^ 2 := sq_nonneg _
  have hdf : ctx.jacobiDiagFg ≠ 0 := ne_of_gt ctx.jacobiDiagFg_pos
  have hdb : ctx.jacobiDiagBg ≠ 0 := ne_of_gt ctx.jacobiDiagBg_pos
  have hfg :
      foreground (ctx.jacobiStep (ctx.jacobiStep g₁) - ctx.jacobiStep (ctx.jacobiStep g₂)) =
      ctx.jacobiSpectralRadius ^ 2 * foreground (g₁ - g₂) := by
    rw [ctx.jacobiSpectralRadius_sq]
    simp only [jacobiStep, foreground, background, Pi.sub_apply, mkLocalUnknown,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hdf, hdb]; ring
  have hbg :
      background (ctx.jacobiStep (ctx.jacobiStep g₁) - ctx.jacobiStep (ctx.jacobiStep g₂)) =
      ctx.jacobiSpectralRadius ^ 2 * background (g₁ - g₂) := by
    rw [ctx.jacobiSpectralRadius_sq]
    simp only [jacobiStep, foreground, background, Pi.sub_apply, mkLocalUnknown,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hdf, hdb]; ring
  dsimp [localInfNorm]
  rw [hfg, hbg, abs_mul, abs_mul, abs_of_nonneg hρ2, mul_max_of_nonneg _ _ hρ2]

/-- Geometric bleed-through decay after `2k` local Jacobi steps. -/
theorem jacobi_even_iterate_error (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (g₀ : LocalUnknown) (k : ℕ) :
    localInfNorm ((ctx.jacobiStep^[2 * k] g₀) - ctx.closedFormSolution) =
      ctx.jacobiSpectralRadius ^ (2 * k) * localInfNorm (g₀ - ctx.closedFormSolution) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ctx.jacobiStep^[2 * (k + 1)] g₀ =
        ctx.jacobiStep (ctx.jacobiStep (ctx.jacobiStep^[2 * k] g₀)) := by
      have : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [this, Function.iterate_add_apply]; rfl
    rw [hstep]
    conv_lhs => rw [← ctx.jacobiStep_closedFormSolution, ← ctx.jacobiStep_closedFormSolution]
    rw [ctx.jacobiStep_two_contraction, ih]
    have hexp : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hexp, pow_add]; ring

end LocalContext

/-! ### Logarithmic Iteration Budgets, Relaxation Window, and Perturbed Contractions -/

/-- Logarithmic termination budget: `k ≥ log(η / E₀) / log q` guarantees `E₀ q^k ≤ η`. -/
theorem geometric_termination_budget {E₀ q η : ℝ} {k : ℕ}
    (hE : 0 < E₀) (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η)
    (hk : Real.log (η / E₀) / Real.log q ≤ (k : ℝ)) :
    E₀ * q ^ k ≤ η := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hmul : (k : ℝ) * Real.log q ≤ Real.log (η / E₀) := by
    have := mul_le_mul_of_nonpos_right hk (le_of_lt hlogq)
    rwa [div_mul_cancel₀ _ (ne_of_lt hlogq)] at this
  have hexp : q ^ k ≤ η / E₀ := by
    rw [← Real.exp_log (pow_pos hq0 k), ← Real.exp_log (div_pos hη hE), Real.exp_le_exp,
      Real.log_pow]
    exact hmul
  exact (le_div_iff₀ hE).mp hexp |> fun h => by linarith

/-- Sharp relaxation contraction window: for `0 ≤ q < 1`, the damped/over-relaxed factor
`1 - r(1 + q)` lies strictly inside `(-1, 1)` iff `0 < r < 2 / (1 + q)`. -/
theorem relaxed_factor_contractive {q r : ℝ} (hq0 : 0 ≤ q)
    (hr0 : 0 < r) (hrMax : r < 2 / (1 + q)) :
    |(1 - r) - r * q| < 1 := by
  have h1q : 0 < 1 + q := by linarith
  have hlt : r * (1 + q) < 2 := (lt_div_iff₀ h1q).mp hrMax
  rw [abs_lt]; constructor <;> nlinarith

/-- Sharpness witness: at `r = 2 / (1 + q)`, the relaxed factor hits `-1` (sign-flip cycle). -/
theorem relaxed_factor_sharp {q : ℝ} (hq0 : 0 ≤ q) :
    let r := 2 / (1 + q)
    (1 - r) - r * q = -1 := by
  intro r
  have h1q : (1 : ℝ) + q ≠ 0 := by linarith
  dsimp [r]; field_simp [h1q]; ring

/-- **Perturbed Contraction Theorem**: if `T` is a `ρ`-contraction (`0 ≤ ρ < 1`) and `P` is a
perturbed implementation (e.g. IEEE 754 float solver) satisfying `dist (P x) (T x) ≤ ε`
everywhere, then after `n` steps `dist (P^[n] x) (T^[n] x) ≤ ε / (1 - ρ)`. -/
theorem perturbed_contraction_dist_le {X : Type*} [PseudoMetricSpace X]
    {T P : X → X} {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ ρ * dist x y)
    (hP : ∀ x, dist (P x) (T x) ≤ ε) (x : X) (n : ℕ) :
    dist (P^[n] x) (T^[n] x) ≤ ε * (1 - ρ ^ n) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc dist (P (P^[n] x)) (T (T^[n] x))
        ≤ dist (P (P^[n] x)) (T (P^[n] x)) + dist (T (P^[n] x)) (T (T^[n] x)) :=
          dist_triangle _ _ _
      _ ≤ ε + ρ * dist (P^[n] x) (T^[n] x) := add_le_add (hP _) (hT _ _)
      _ ≤ ε + ρ * (ε * (1 - ρ ^ n) / (1 - ρ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left ih hρ0) _
      _ = ε * (1 - ρ ^ (n + 1)) / (1 - ρ) := by
          have hne : 1 - ρ ≠ 0 := ne_of_gt h1ρ
          field_simp [hne]; ring

theorem perturbed_contraction_uniform {X : Type*} [PseudoMetricSpace X]
    {T P : X → X} {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    (hT : ∀ x y, dist (T x) (T y) ≤ ρ * dist x y)
    (hP : ∀ x, dist (P x) (T x) ≤ ε) (x : X) (n : ℕ) :
    dist (P^[n] x) (T^[n] x) ≤ ε / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpow : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  have hstep := perturbed_contraction_dist_le hρ0 hρ1 hT hP x n
  refine hstep.trans ?_
  rw [div_le_div_iff_of_pos_right h1ρ]
  nlinarith

end FastMLFE2
