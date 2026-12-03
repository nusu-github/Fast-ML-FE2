import FastMLFE2.IEEE754.Model
import FastMLFE2.MeanResidual

namespace FastMLFE2.IEEE754

/-!
# Machine-Checked Floating-Point Pathologies of Naive Fast ML-FE

Proves five concrete IEEE 754 failure mechanisms explaining why naive implementations
(Germer/PyMatting's `2 × 2` Cramer formula and unscaled `1 / W` Sherman-Morrison) fail:
1. **Cramer Determinant Overflow**: `a00 * a11 > Ω` for `s ≥ √Ω` (`s = 256` in FP16, `2^64` FP32).
2. **Cramer Absorption / Zero-Determinant Collapse**: `fl(α² + s) = α²` collapses `det` to `0`
   (division by zero → `NaN`) even for normal `s > μ_min` (`s = 2^(-28)` in FP32).
3. **Cramer Catastrophic Cancellation**: subtraction condition number `1 + 2 α²(1-α)² / (s(s+q))`
   blows up as `Θ(1/s)` — exceeding `6,000` at PyMatting's default `ε_r = 10⁻⁵` (> 12.5 bits lost).
4. **Unscaled `1 / W` Subnormal Reciprocal Blowup**: `1 / W > Ω` (overflow to `+∞` → `NaN`)
   whenever `0 < W < 1 / Ω` — catching FP16 at `W = 10⁻⁵` and FP32 at `W = 2^(-128)`.
5. **Unscaled Weight-Sum Overflow**: four finite weights `w ∈ (Ω/4, Ω]` overflow `W = 4w > Ω`.
-/

/-! ### 1. Cramer Determinant Overflow -/

/-- Whenever `s > √Ω`, the diagonal product `(α² + s)((1 - α)² + s)` in Cramer's rule overflows
`fmt.maxFinite` even though `s` itself is well inside `fmt.InRange`. -/
theorem cramer_diag_mul_overflow (fmt : FloatFormat) {α s : ℝ}
    (hs0 : 0 ≤ s) (hsq : fmt.maxFinite < s ^ 2) :
    ¬ fmt.InRange ((α ^ 2 + s) * ((1 - α) ^ 2 + s)) := by
  intro hIn
  have h1 : 0 ≤ α ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
  have hprod : s ^ 2 ≤ (α ^ 2 + s) * ((1 - α) ^ 2 + s) := by nlinarith
  have habs : (α ^ 2 + s) * ((1 - α) ^ 2 + s) ≤ fmt.maxFinite := by
    have := (abs_le.mp hIn).2; exact this
  linarith

/-- Concrete FP16 overflow witness: `s = 256` is tiny compared to `Ω₁₆ = 65504`, yet Cramer's
`a00 * a11` immediately overflows `binary16`. -/
theorem cramer_overflow_binary16 (α : ℝ) :
    binary16.InRange (256 : ℝ) ∧
    ¬ binary16.InRange ((α ^ 2 + 256) * ((1 - α) ^ 2 + 256)) := by
  have hmax : binary16.maxFinite = 65504 := by
    norm_num [FloatFormat.maxFinite, binary16]
  refine ⟨by rw [FloatFormat.InRange, hmax]; norm_num, ?_⟩
  exact cramer_diag_mul_overflow binary16 (by norm_num) (by rw [hmax]; norm_num)

/-- Concrete FP32 overflow witness: `s = 2^64` is strictly inside `binary32` (`Ω₃₂ ≈ 3.4 × 10^38`),
yet Cramer's `a00 * a11` overflows `binary32`. -/
theorem cramer_overflow_binary32 (α : ℝ) :
    binary32.InRange ((2 : ℝ) ^ (64 : ℕ)) ∧
    ¬ binary32.InRange ((α ^ 2 + (2 : ℝ) ^ (64 : ℕ)) * ((1 - α) ^ 2 + (2 : ℝ) ^ (64 : ℕ))) := by
  have hlt : binary32.maxFinite < (2 : ℝ) ^ (128 : ℤ) :=
    binary32.maxFinite_lt_two_pow_succ_emax
  have hge : (2 : ℝ) ^ (127 : ℤ) ≤ binary32.maxFinite := binary32.maxFinite_ge_pow_emax
  refine ⟨?_, ?_⟩
  · rw [FloatFormat.InRange, abs_of_nonneg (by positivity)]
    have hpow : (2 : ℝ) ^ (64 : ℕ) ≤ (2 : ℝ) ^ (127 : ℤ) := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact hpow.trans hge
  · refine cramer_diag_mul_overflow binary32 (by positivity) ?_
    have hsq : ((2 : ℝ) ^ (64 : ℕ)) ^ 2 = (2 : ℝ) ^ (128 : ℤ) := by norm_num
    linarith

/-! ### 2. Cramer Absorption / Zero-Determinant Collapse -/

/-- If `s > 0` is absorbed into `α²` and `(1 - α)²` by floating-point addition (which occurs
whenever `s < ulp(α²) / 2`), then the floating-point Cramer determinant `a00*a11 - a01*a01`
evaluates to **exact zero** even though the mathematical determinant `s(s + q(α))` is strictly
positive! -/
theorem cramer_absorption_zero_det {fmt : FloatFormat} (M : RoundingModel fmt)
    {α s : ℝ} (hs : 0 < s)
    (habs0 : M.flAdd (α ^ 2) s = α ^ 2)
    (habs1 : M.flAdd ((1 - α) ^ 2) s = (1 - α) ^ 2)
    (hexact : M.flMul (α ^ 2) ((1 - α) ^ 2) = M.flMul (M.flMul α (1 - α)) (M.flMul α (1 - α))) :
    0 < s * (s + qAlpha α) ∧
    M.flSub (M.flMul (M.flAdd (α ^ 2) s) (M.flAdd ((1 - α) ^ 2) s))
            (M.flMul (M.flMul α (1 - α)) (M.flMul α (1 - α))) = 0 := by
  refine ⟨mul_pos hs (by linarith [qAlpha_pos α]), ?_⟩
  rw [habs0, habs1, hexact, M.flSub_self]

/-- In `binary32`, `s = 2^(-28)` is a perfectly valid normal float (`s > μ_min = 2^(-126)`), yet
at `α = 1/2` it falls strictly below half a ULP of `α² = 1/4` (`(1/4) * u = 2^(-26)`), triggering
complete absorption in `fl(1/4 + s) = 1/4`. -/
theorem cramer_absorption_regime_binary32 :
    binary32.InNormalRange ((2 : ℝ) ^ (-28 : ℤ)) ∧
    (2 : ℝ) ^ (-28 : ℤ) < (1 / 4 : ℝ) * binary32.unitRoundoff := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [FloatFormat.minNormal, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  · rw [abs_of_pos (by positivity)]
    have h1 : (2 : ℝ) ^ (-28 : ℤ) ≤ 16 := by
      calc (2 : ℝ) ^ (-28 : ℤ) ≤ (2 : ℝ) ^ (4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
        _ = 16 := by norm_num
    exact h1.trans binary32.sixteen_le_maxFinite
  · norm_num [FloatFormat.unitRoundoff, binary32]

/-! ### 3. Cramer Catastrophic Cancellation Condition Blowup -/

/-- Subtraction condition number `(a00·a11 + a01²) / (a00·a11 - a01²)` for Cramer's determinant. -/
noncomputable def cramerDetCancelCond (α s : ℝ) : ℝ :=
  ((α ^ 2 + s) * ((1 - α) ^ 2 + s) + (α * (1 - α)) ^ 2) /
    ((α ^ 2 + s) * ((1 - α) ^ 2 + s) - (α * (1 - α)) ^ 2)

/-- Exact formula: `cramerDetCancelCond α s = 1 + 2 α²(1 - α)² / (s (s + q(α)))`. -/
theorem cramerDetCancelCond_eq (α : ℝ) {s : ℝ} (hs : 0 < s) :
    cramerDetCancelCond α s = 1 + 2 * (α * (1 - α)) ^ 2 / (s * (s + qAlpha α)) := by
  have hd : s * (s + qAlpha α) ≠ 0 := ne_of_gt (mul_pos hs (by linarith [qAlpha_pos α]))
  have hsub : (α ^ 2 + s) * ((1 - α) ^ 2 + s) - (α * (1 - α)) ^ 2 = s * (s + qAlpha α) := by
    simp only [qAlpha]; ring
  have hnum : (α ^ 2 + s) * ((1 - α) ^ 2 + s) + (α * (1 - α)) ^ 2 =
      s * (s + qAlpha α) + 2 * (α * (1 - α)) ^ 2 := by
    simp only [qAlpha]; ring
  dsimp [cramerDetCancelCond]
  rw [hsub, hnum, add_div, div_self hd]

/-- At `α = 1/2` and PyMatting's default `ε_r = 10⁻⁵` (`s = 4 · 10⁻⁵`), Cramer's determinant
subtraction suffers a cancellation amplification factor exceeding **6,000** (> 12.5 bits of
precision lost immediately!). -/
theorem cramerDetCancelCond_pymatting_default :
    (6000 : ℝ) < cramerDetCancelCond (1 / 2) (4 * (10 : ℝ) ^ (-5 : ℤ)) := by
  rw [cramerDetCancelCond_eq (1 / 2) (by positivity)]
  norm_num [qAlpha]

/-! ### 4. Unscaled `1 / W` Subnormal Reciprocal Blowup -/

/-- Even in unscaled Sherman-Morrison (`inv_W = 1 / W`), whenever `0 < W < 1 / Ω` the reciprocal
`1 / W` overflows `fmt.maxFinite` (producing `+∞` and then `0 * ∞ = NaN`), despite `W > 0`. -/
theorem unscaled_inv_weight_overflow (fmt : FloatFormat) {W : ℝ}
    (hW0 : 0 < W) (hWsmall : W < 1 / fmt.maxFinite) :
    ¬ fmt.InRange (1 / W) := by
  intro hIn
  have hle : 1 / W ≤ fmt.maxFinite := (abs_le.mp hIn).2
  have h1 : 1 ≤ fmt.maxFinite * W := (div_le_iff₀ hW0).mp hle
  have h2 : W * fmt.maxFinite < 1 := (lt_div_iff₀ fmt.maxFinite_pos).mp hWsmall
  linarith

/-- Concrete FP16 witness: `W = 10⁻⁵` (PyMatting's default scale!) overflows `1 / W` in FP16. -/
theorem unscaled_inv_weight_overflow_binary16 :
    0 < (10 : ℝ) ^ (-5 : ℤ) ∧ ¬ binary16.InRange (1 / (10 : ℝ) ^ (-5 : ℤ)) := by
  have hmax : binary16.maxFinite = 65504 := by norm_num [FloatFormat.maxFinite, binary16]
  refine ⟨by positivity, unscaled_inv_weight_overflow binary16 (by positivity) ?_⟩
  rw [hmax]; norm_num

/-- Concrete FP32 witness: `W = 2^(-128)` is strictly positive (above `η_min = 2^(-149)`), yet
`1 / W = 2^128 > Ω₃₂` overflows `binary32` to `+∞`! -/
theorem unscaled_inv_weight_overflow_binary32 :
    binary32.minSubnormal ≤ (2 : ℝ) ^ (-128 : ℤ) ∧
    ¬ binary32.InRange (1 / (2 : ℝ) ^ (-128 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · dsimp [FloatFormat.minSubnormal, binary32]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  · refine unscaled_inv_weight_overflow binary32 (by positivity) ?_
    have hlt : binary32.maxFinite < (2 : ℝ) ^ (128 : ℤ) :=
      binary32.maxFinite_lt_two_pow_succ_emax
    rw [lt_div_iff₀ binary32.maxFinite_pos]
    have hinv : (2 : ℝ) ^ (-128 : ℤ) * (2 : ℝ) ^ (128 : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num)]; simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-128 : ℤ) := by positivity
    nlinarith

/-! ### 5. Unscaled Weight-Sum Overflow -/

/-- Four equal finite neighbor weights `w ∈ (Ω/4, Ω]` individually fit in `fmt.InRange`, yet
their unscaled sum `W = 4w` overflows `fmt.maxFinite` (collapsing `1 / W` to `0` and turning
`sum_wF * inv_W` into `0` or `NaN`). -/
theorem unscaled_weight_sum_overflow (fmt : FloatFormat) {w : ℝ}
    (hwlo : fmt.maxFinite / 4 < w) (hwhi : w ≤ fmt.maxFinite) :
    fmt.InRange w ∧ ¬ fmt.InRange (4 * w) := by
  have hw0 : 0 < w := by linarith [fmt.maxFinite_pos]
  refine ⟨by rw [FloatFormat.InRange, abs_of_pos hw0]; exact hwhi, ?_⟩
  intro hIn
  have hle : 4 * w ≤ fmt.maxFinite := (abs_le.mp hIn).2
  linarith

/-! ### 6. Unfactored Residual Constant-Field Drift vs Factored Residual Exact Zero -/

/-- Whenever the unfactored compositing expression `flComp = fl(α·c + (1 - α)·c)` rounds away from
`c` by at least `μ_min` (e.g. `±u`), the naive residual `flSub c flComp` is **strictly nonzero**
on an exact constant field `I = F̄ = B̄ = c`, whereas the factored residual
`flFma α (flSub c c) (flMul α1 (flSub c c))` vanishes **identically (`= 0`)**. -/
theorem unfactored_residual_const_drift {fmt : FloatFormat} (M : RoundingModel fmt)
    {α α1 c flComp : ℝ} (hdiff : fmt.InNormalRange (c - flComp)) :
    M.flSub c flComp ≠ 0 ∧
    M.flFma α (M.flSub c c) (M.flMul α1 (M.flSub c c)) = 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have herr := M.rd_normal_error (c - flComp) hdiff
    dsimp [RoundingModel.flSub] at h0
    rw [h0, zero_sub, abs_neg] at herr
    have hpos : 0 < |c - flComp| := lt_of_lt_of_le fmt.minNormal_pos hdiff.1
    have hu := fmt.unitRoundoff_le_quarter
    nlinarith
  · simp [RoundingModel.flSub_self, RoundingModel.flMul, RoundingModel.flFma, M.rd_zero]

/-- Concrete tie-free IEEE 754 witness for unfactored constant-field drift across every standard
format (`u ≤ 1/32`: BF16, FP16, FP32, FP64): with `α = 1/16 + (3/8)u` and `c = 1 - 9u`,
- `1 - α` is strictly within `< u/2` of `15/16` (rounds to `α1 = 15/16`),
- `α1 · c` lies strictly more than `u/2` above `15/16 - 9u` (rounds up to `15/16 - 8u`),
- `α · c + (15/16 - 8u)` lies strictly more than `u/2` above `c = 1 - 9u` (rounds up to `c + u`,
  producing a nonzero `-u` residual drift even with FMA!). -/
theorem unfactored_residual_drift_witness (fmt : FloatFormat) (hu : fmt.unitRoundoff ≤ 1 / 32) :
    let u := fmt.unitRoundoff
    let α := (1 : ℝ) / 16 + (3 / 8) * u
    let c := 1 - 9 * u
    |(1 - α) - 15 / 16| < u / 2 ∧
    u / 2 < (15 / 16) * c - (15 / 16 - 9 * u) ∧
    u / 2 < (α * c + (15 / 16 - 8 * u)) - c := by
  intro u α c
  have hu0 : 0 < u := fmt.unitRoundoff_pos
  refine ⟨?_, ?_, ?_⟩
  · dsimp [α]; rw [abs_lt]; constructor <;> linarith
  · dsimp [c]; linarith
  · dsimp [α, c]; nlinarith

end FastMLFE2.IEEE754
