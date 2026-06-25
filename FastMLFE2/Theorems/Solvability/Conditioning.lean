import FastMLFE2.Theorems.Solvability.Invertibility

namespace FastMLFE2.Theorems

open FastMLFE2.Core
open FastMLFE2.Assumptions
open FastMLFE2.Core.LocalContext

namespace LocalContext

variable {ι : Type*} [Fintype ι]

private def alphaQuadratic (ctx : LocalContext ι) : ℝ :=
  ctx.alphaCenter ^ 2 + (1 - ctx.alphaCenter) ^ 2

private def orthVec (ctx : LocalContext ι) : LocalUnknown :=
  ![1 - ctx.alphaCenter, -ctx.alphaCenter]

theorem normalMatrix_eq_totalWeight_plus_uOuter
    (ctx : LocalContext ι) :
    ctx.normalMatrix =
      ![![ctx.totalWeight + ctx.alphaCenter ^ 2,
          ctx.alphaCenter * (1 - ctx.alphaCenter)],
        ![ctx.alphaCenter * (1 - ctx.alphaCenter),
          ctx.totalWeight + (1 - ctx.alphaCenter) ^ 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LocalContext.normalMatrix, add_comm]

omit [Fintype ι] in
theorem alphaQuadratic_eq_two_mul_sq_sub_two_mul_add_one
    (ctx : LocalContext ι) :
    alphaQuadratic ctx = 2 * ctx.alphaCenter ^ 2 - 2 * ctx.alphaCenter + 1 := by
  simp [alphaQuadratic]; ring

theorem one_half_le_alphaQuadratic
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    (1 : ℝ) / 2 ≤ alphaQuadratic ctx := by
  nlinarith [alphaQuadratic_eq_two_mul_sq_sub_two_mul_add_one ctx,
    sq_nonneg (ctx.alphaCenter - (1 : ℝ) / 2)]

theorem alphaQuadratic_le_one
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    alphaQuadratic ctx ≤ 1 := by
  nlinarith [alphaQuadratic_eq_two_mul_sq_sub_two_mul_add_one ctx,
    CoreMathAssumptions.alphaCenterBounded (ctx := ctx)]

omit [Fintype ι] in
theorem alphaQuadratic_eq_one_of_alpha_zero
    (ctx : LocalContext ι) (hα : ctx.alphaCenter = 0) :
    alphaQuadratic ctx = 1 := by simp [alphaQuadratic, hα]

omit [Fintype ι] in
theorem alphaQuadratic_eq_one_of_alpha_one
    (ctx : LocalContext ι) (hα : ctx.alphaCenter = 1) :
    alphaQuadratic ctx = 1 := by simp [alphaQuadratic, hα]

omit [Fintype ι] in
theorem alphaQuadratic_eq_one_half_of_alpha_half
    (ctx : LocalContext ι) (hα : ctx.alphaCenter = (1 : ℝ) / 2) :
    alphaQuadratic ctx = (1 : ℝ) / 2 := by unfold alphaQuadratic; rw [hα]; norm_num

theorem normalMatrix_mulVec_uVec
    (ctx : LocalContext ι) :
    ctx.normalMatrix.mulVec (uVec ctx.alphaCenter) =
      fun i => (ctx.totalWeight + alphaQuadratic ctx) * uVec ctx.alphaCenter i := by
  ext i; fin_cases i <;>
    simp [alphaQuadratic, uVec, foreground, background,
      LocalContext.normalMatrix_mulVec_foreground, LocalContext.normalMatrix_mulVec_background] <;>
    ring_nf

theorem normalMatrix_mulVec_orthVec
    (ctx : LocalContext ι) :
    ctx.normalMatrix.mulVec (orthVec ctx) =
      fun i => ctx.totalWeight * orthVec ctx i := by
  ext i; fin_cases i <;>
    simp [orthVec, foreground, background,
      LocalContext.normalMatrix_mulVec_foreground, LocalContext.normalMatrix_mulVec_background] <;>
    ring_nf

omit [Fintype ι] in
theorem uVec_ne_zero (ctx : LocalContext ι) : uVec ctx.alphaCenter ≠ 0 := by
  intro h
  have hfg := congrArg foreground h; have hbg := congrArg background h
  simp [foreground, background, uVec] at hfg hbg; nlinarith

omit [Fintype ι] in
theorem orthVec_ne_zero (ctx : LocalContext ι) : orthVec ctx ≠ 0 := by
  intro h
  have hfg := congrArg foreground h; have hbg := congrArg background h
  simp [foreground, background, orthVec] at hfg hbg; nlinarith

theorem totalWeight_is_local_eigenvalue (ctx : LocalContext ι) :
    ∃ v : LocalUnknown, v ≠ 0 ∧
      ctx.normalMatrix.mulVec v = fun i => ctx.totalWeight * v i :=
  ⟨_, orthVec_ne_zero ctx, normalMatrix_mulVec_orthVec ctx⟩

theorem totalWeight_add_alphaQuadratic_is_local_eigenvalue (ctx : LocalContext ι) :
    ∃ v : LocalUnknown, v ≠ 0 ∧
      ctx.normalMatrix.mulVec v = fun i => (ctx.totalWeight + alphaQuadratic ctx) * v i :=
  ⟨_, uVec_ne_zero ctx, normalMatrix_mulVec_uVec ctx⟩

noncomputable def localConditionNumber (ctx : LocalContext ι) : ℝ :=
  (ctx.totalWeight + alphaQuadratic ctx) / ctx.totalWeight

noncomputable def localConditionUpperEnvelope (W : ℝ) : ℝ :=
  1 + 1 / W

noncomputable def localRoundoffEnvelope
    (ctx : LocalContext ι)
    (constant unitRoundoff : ℝ) : ℝ :=
  constant * localConditionNumber ctx * unitRoundoff

theorem localConditionNumber_eq_one_add_alphaQuadratic_div_totalWeight
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    localConditionNumber ctx = 1 + alphaQuadratic ctx / ctx.totalWeight := by
  rw [localConditionNumber]; field_simp [(totalWeight_pos ctx).ne']

theorem localConditionNumber_lower_bound
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    1 + ((1 : ℝ) / 2) / ctx.totalWeight ≤ localConditionNumber ctx := by
  rw [localConditionNumber_eq_one_add_alphaQuadratic_div_totalWeight]
  gcongr
  · exact (totalWeight_pos ctx).le
  · exact one_half_le_alphaQuadratic ctx

theorem localConditionNumber_upper_bound
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    localConditionNumber ctx ≤ 1 + 1 / ctx.totalWeight := by
  rw [localConditionNumber_eq_one_add_alphaQuadratic_div_totalWeight]
  gcongr
  · exact (totalWeight_pos ctx).le
  · exact alphaQuadratic_le_one ctx

theorem localConditionNumber_le_upperEnvelope
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    localConditionNumber ctx ≤ localConditionUpperEnvelope ctx.totalWeight := by
  simpa [localConditionUpperEnvelope] using localConditionNumber_upper_bound ctx

theorem localConditionUpperEnvelope_anti_mono
    {W₁ W₂ : ℝ}
    (hW₁ : 0 < W₁)
    (hW₁W₂ : W₁ ≤ W₂) :
    localConditionUpperEnvelope W₂ ≤ localConditionUpperEnvelope W₁ := by
  have hW₂ : 0 < W₂ := lt_of_lt_of_le hW₁ hW₁W₂
  unfold localConditionUpperEnvelope
  have hinv : 1 / W₂ ≤ 1 / W₁ := by
    rw [div_le_div_iff₀ hW₂ hW₁]
    nlinarith
  linarith

theorem localConditionNumber_le_upperEnvelope_of_totalWeight_ge
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    {Wmin : ℝ}
    (hWmin : 0 < Wmin)
    (hWmin_le : Wmin ≤ ctx.totalWeight) :
    localConditionNumber ctx ≤ localConditionUpperEnvelope Wmin := by
  exact (localConditionNumber_le_upperEnvelope ctx).trans
    (localConditionUpperEnvelope_anti_mono hWmin hWmin_le)

theorem localRoundoffEnvelope_le_of_conditionNumber_le
    (ctx : LocalContext ι)
    {constant unitRoundoff κmax ε : ℝ}
    (hconstant : 0 ≤ constant)
    (hunit : 0 ≤ unitRoundoff)
    (hκ : localConditionNumber ctx ≤ κmax)
    (hbudget : constant * κmax * unitRoundoff ≤ ε) :
    localRoundoffEnvelope ctx constant unitRoundoff ≤ ε := by
  unfold localRoundoffEnvelope
  have hmul₁ :
      constant * localConditionNumber ctx ≤ constant * κmax :=
    mul_le_mul_of_nonneg_left hκ hconstant
  have hmul₂ :
      constant * localConditionNumber ctx * unitRoundoff ≤
        constant * κmax * unitRoundoff :=
    mul_le_mul_of_nonneg_right hmul₁ hunit
  exact hmul₂.trans hbudget

theorem localRoundoffEnvelope_le_of_totalWeight_ge
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    {constant unitRoundoff Wmin ε : ℝ}
    (hconstant : 0 ≤ constant)
    (hunit : 0 ≤ unitRoundoff)
    (hWmin : 0 < Wmin)
    (hWmin_le : Wmin ≤ ctx.totalWeight)
    (hbudget : constant * localConditionUpperEnvelope Wmin * unitRoundoff ≤ ε) :
    localRoundoffEnvelope ctx constant unitRoundoff ≤ ε :=
  localRoundoffEnvelope_le_of_conditionNumber_le ctx hconstant hunit
    (localConditionNumber_le_upperEnvelope_of_totalWeight_ge ctx hWmin hWmin_le)
    hbudget

theorem localConditionNumber_eq_best_case_of_alpha_half
    (ctx : LocalContext ι) [CoreMathAssumptions ctx]
    (hα : ctx.alphaCenter = (1 : ℝ) / 2) :
    localConditionNumber ctx = 1 + ((1 : ℝ) / 2) / ctx.totalWeight := by
  rw [localConditionNumber_eq_one_add_alphaQuadratic_div_totalWeight,
    alphaQuadratic_eq_one_half_of_alpha_half ctx hα]

theorem localConditionNumber_eq_worst_case_of_alpha_zero
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (hα : ctx.alphaCenter = 0) :
    localConditionNumber ctx = 1 + 1 / ctx.totalWeight := by
  rw [localConditionNumber_eq_one_add_alphaQuadratic_div_totalWeight,
    alphaQuadratic_eq_one_of_alpha_zero ctx hα]

theorem localConditionNumber_eq_worst_case_of_alpha_one
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] (hα : ctx.alphaCenter = 1) :
    localConditionNumber ctx = 1 + 1 / ctx.totalWeight := by
  rw [localConditionNumber_eq_one_add_alphaQuadratic_div_totalWeight,
    alphaQuadratic_eq_one_of_alpha_one ctx hα]

theorem localConditionNumber_bounds
    (ctx : LocalContext ι) [CoreMathAssumptions ctx] :
    1 + ((1 : ℝ) / 2) / ctx.totalWeight ≤ localConditionNumber ctx ∧
      localConditionNumber ctx ≤ 1 + 1 / ctx.totalWeight :=
  ⟨localConditionNumber_lower_bound ctx, localConditionNumber_upper_bound ctx⟩

end LocalContext

end FastMLFE2.Theorems
