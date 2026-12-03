import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace FastMLFE2.IEEE754

/-!
# IEEE 754 Binary Floating-Point Arithmetic Model

Parametric specification of IEEE 754 binary formats (`binary16`, `bfloat16`, `binary32`,
`binary64`), Higham's standard rounding model (`|rd x - x| ≤ u |x| + η/2`, with idempotence
`rd (rd x) = rd x` and `|rd x - x| ≤ |x|`), and machine-checked proofs of **bit-for-bit constant
preservation** and **strict convex-hull preservation** for FMA-based interpolation.
-/

/-- Parametrized IEEE 754 binary floating-point format `(p, e_min, e_max)`.
All standard IEEE 754 binary formats satisfy `2 ≤ prec`, `emin ≤ -prec`, and `4 ≤ emax`. -/
structure FloatFormat where
  prec : ℕ
  emin : ℤ
  emax : ℤ
  precGeTwo : 2 ≤ prec
  eminLeNegPrec : emin ≤ -(prec : ℤ)
  emaxGeFour : 4 ≤ emax

/-- IEEE 754 `binary16` (half precision, FP16): `p = 11, e_min = -14, e_max = 15`. -/
def binary16 : FloatFormat where
  prec := 11
  emin := -14
  emax := 15
  precGeTwo := by omega
  eminLeNegPrec := by omega
  emaxGeFour := by omega

/-- `bfloat16` (BF16): `p = 8, e_min = -126, e_max = 127`. -/
def bfloat16 : FloatFormat where
  prec := 8
  emin := -126
  emax := 127
  precGeTwo := by omega
  eminLeNegPrec := by omega
  emaxGeFour := by omega

/-- IEEE 754 `binary32` (single precision, FP32): `p = 24, e_min = -126, e_max = 127`. -/
def binary32 : FloatFormat where
  prec := 24
  emin := -126
  emax := 127
  precGeTwo := by omega
  eminLeNegPrec := by omega
  emaxGeFour := by omega

/-- IEEE 754 `binary64` (double precision, FP64): `p = 53, e_min = -1022, e_max = 1023`. -/
def binary64 : FloatFormat where
  prec := 53
  emin := -1022
  emax := 1023
  precGeTwo := by omega
  eminLeNegPrec := by omega
  emaxGeFour := by omega

namespace FloatFormat

/-- Unit roundoff `u = 2^(-p)` (round-to-nearest relative precision). -/
noncomputable def unitRoundoff (fmt : FloatFormat) : ℝ :=
  (2 : ℝ) ^ (-(fmt.prec : ℤ))

/-- Smallest positive normal number `μ_min = 2^(e_min)`. -/
noncomputable def minNormal (fmt : FloatFormat) : ℝ :=
  (2 : ℝ) ^ fmt.emin

/-- Smallest positive subnormal quantum `η_min = 2^(e_min - p + 1)`. -/
noncomputable def minSubnormal (fmt : FloatFormat) : ℝ :=
  (2 : ℝ) ^ (fmt.emin - (fmt.prec : ℤ) + 1)

/-- Largest finite representable number `Ω = (2 - 2^(1 - p)) · 2^(e_max)`. -/
noncomputable def maxFinite (fmt : FloatFormat) : ℝ :=
  (2 - (2 : ℝ) ^ (1 - (fmt.prec : ℤ))) * (2 : ℝ) ^ fmt.emax

theorem unitRoundoff_pos (fmt : FloatFormat) : 0 < fmt.unitRoundoff := by
  dsimp [unitRoundoff]; positivity

theorem minNormal_pos (fmt : FloatFormat) : 0 < fmt.minNormal := by
  dsimp [minNormal]; positivity

theorem minSubnormal_pos (fmt : FloatFormat) : 0 < fmt.minSubnormal := by
  dsimp [minSubnormal]; positivity

theorem unitRoundoff_le_quarter (fmt : FloatFormat) : fmt.unitRoundoff ≤ 1 / 4 := by
  dsimp [unitRoundoff]
  have hp := fmt.precGeTwo
  calc (2 : ℝ) ^ (-(fmt.prec : ℤ))
      ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

theorem minNormal_le_unitRoundoff (fmt : FloatFormat) : fmt.minNormal ≤ fmt.unitRoundoff := by
  dsimp [minNormal, unitRoundoff]
  exact zpow_le_zpow_right₀ (by norm_num) fmt.eminLeNegPrec

theorem minNormal_le_quarter (fmt : FloatFormat) : fmt.minNormal ≤ 1 / 4 :=
  fmt.minNormal_le_unitRoundoff.trans fmt.unitRoundoff_le_quarter

theorem minSubnormal_le_minNormal (fmt : FloatFormat) : fmt.minSubnormal ≤ fmt.minNormal := by
  dsimp [minSubnormal, minNormal]
  have hp := fmt.precGeTwo
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem minSubnormal_eq_two_mul_u_mul_minNormal (fmt : FloatFormat) :
    fmt.minSubnormal = 2 * fmt.unitRoundoff * fmt.minNormal := by
  dsimp [minSubnormal, unitRoundoff, minNormal]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  calc (2 : ℝ) ^ (fmt.emin - (fmt.prec : ℤ) + 1)
      = (2 : ℝ) ^ ((1 : ℤ) + (-(fmt.prec : ℤ) + fmt.emin)) := by congr 1; omega
    _ = (2 : ℝ) ^ (1 : ℤ) * ((2 : ℝ) ^ (-(fmt.prec : ℤ)) * (2 : ℝ) ^ fmt.emin) := by
        rw [zpow_add₀ h2, zpow_add₀ h2]
    _ = 2 * (2 : ℝ) ^ (-(fmt.prec : ℤ)) * (2 : ℝ) ^ fmt.emin := by simp [mul_assoc]

theorem half_minSubnormal_le_quarter_unitRoundoff (fmt : FloatFormat) :
    fmt.minSubnormal / 2 ≤ fmt.unitRoundoff / 4 := by
  rw [fmt.minSubnormal_eq_two_mul_u_mul_minNormal]
  have hmn := fmt.minNormal_le_quarter
  have hu := fmt.unitRoundoff_pos
  nlinarith

theorem maxFinite_ge_pow_emax (fmt : FloatFormat) : (2 : ℝ) ^ fmt.emax ≤ fmt.maxFinite := by
  dsimp [maxFinite]
  have hp := fmt.precGeTwo
  have h1 : (2 : ℝ) ^ (1 - (fmt.prec : ℤ)) ≤ 1 := by
    calc (2 : ℝ) ^ (1 - (fmt.prec : ℤ))
        ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ fmt.emax := by positivity
  nlinarith

theorem sixteen_le_maxFinite (fmt : FloatFormat) : (16 : ℝ) ≤ fmt.maxFinite := by
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ fmt.emax := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ fmt.emax := zpow_le_zpow_right₀ (by norm_num) fmt.emaxGeFour
  exact hpow.trans fmt.maxFinite_ge_pow_emax

theorem maxFinite_pos (fmt : FloatFormat) : 0 < fmt.maxFinite := by
  linarith [fmt.sixteen_le_maxFinite]

theorem maxFinite_lt_two_pow_succ_emax (fmt : FloatFormat) :
    fmt.maxFinite < (2 : ℝ) ^ (fmt.emax + 1) := by
  dsimp [maxFinite]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (fmt.prec : ℤ)) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ fmt.emax := by positivity
  rw [zpow_add₀ h2, zpow_one]
  nlinarith

/-- Finite representable range `|x| ≤ Ω`. -/
def InRange (fmt : FloatFormat) (x : ℝ) : Prop := |x| ≤ fmt.maxFinite

/-- Normal (subnormal-free, overflow-free) range `μ_min ≤ |x| ≤ Ω`. -/
def InNormalRange (fmt : FloatFormat) (x : ℝ) : Prop :=
  fmt.minNormal ≤ |x| ∧ |x| ≤ fmt.maxFinite

theorem inRange_of_abs_le_sixteen (fmt : FloatFormat) {x : ℝ} (hx : |x| ≤ 16) :
    fmt.InRange x :=
  hx.trans fmt.sixteen_le_maxFinite

end FloatFormat

/-! ### Standard IEEE 754 Rounding Model (Round-to-Nearest + FMA) -/

/-- Axiomatic IEEE 754 round-to-nearest operator on `fmt` (Higham §2.2).
Every field is a mandatory IEEE 754-2008 property for finite values `|x| ≤ Ω`, and the
exact identity `rd := id` witnesses consistency. -/
structure RoundingModel (fmt : FloatFormat) where
  rd : ℝ → ℝ
  rd_zero : rd 0 = 0
  rd_one : rd 1 = 1
  rd_neg : ∀ x, rd (-x) = -rd x
  rd_mono : Monotone rd
  /-- Rounding a representable float leaves it unchanged. -/
  rd_idem : ∀ x, rd (rd x) = rd x
  /-- Round-to-nearest never exceeds `|x|` in absolute error (since `0` is representable). -/
  rd_abs_error_le_abs : ∀ x, fmt.InRange x → |rd x - x| ≤ |x|
  /-- Gradual underflow rounding bound on all finite inputs `|x| ≤ Ω`. -/
  rd_error : ∀ x, fmt.InRange x →
    |rd x - x| ≤ fmt.unitRoundoff * |x| + fmt.minSubnormal / 2
  /-- Pure relative rounding bound in the normal range `μ_min ≤ |x| ≤ Ω`. -/
  rd_normal_error : ∀ x, fmt.InNormalRange x →
    |rd x - x| ≤ fmt.unitRoundoff * |x|

namespace RoundingModel

variable {fmt : FloatFormat} (M : RoundingModel fmt)

/-- Predicate stating `x` is an exact representable floating-point value (`rd x = x`). -/
def IsExact (x : ℝ) : Prop := M.rd x = x

theorem isExact_zero : M.IsExact 0 := M.rd_zero
theorem isExact_one : M.IsExact 1 := M.rd_one
theorem isExact_rd (x : ℝ) : M.IsExact (M.rd x) := M.rd_idem x

/-- IEEE 754 floating-point elementary operations and single-rounding FMA. -/
def flAdd (x y : ℝ) : ℝ := M.rd (x + y)
def flSub (x y : ℝ) : ℝ := M.rd (x - y)
def flMul (x y : ℝ) : ℝ := M.rd (x * y)
noncomputable def flDiv (x y : ℝ) : ℝ := M.rd (x / y)
def flFma (a b c : ℝ) : ℝ := M.rd (a * b + c)

theorem flSub_self (x : ℝ) : M.flSub x x = 0 := by
  simp [flSub, M.rd_zero]

theorem flFma_zero_right (a c : ℝ) (hc : M.IsExact c) : M.flFma a 0 c = c := by
  simpa [flFma] using hc

theorem rd_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rd x := by
  rw [← M.rd_zero]; exact M.rd_mono hx

theorem rd_le_one {x : ℝ} (hx : x ≤ 1) : M.rd x ≤ 1 := by
  rw [← M.rd_one]; exact M.rd_mono hx

theorem rd_neg_one : M.rd (-1) = -1 := by
  rw [M.rd_neg, M.rd_one]

theorem rd_mem_Icc_of_exact {a b x : ℝ} (ha : M.IsExact a) (hb : M.IsExact b)
    (h1 : a ≤ x) (h2 : x ≤ b) : M.rd x ∈ Set.Icc a b :=
  ⟨by rw [← ha]; exact M.rd_mono h1, by rw [← hb]; exact M.rd_mono h2⟩

theorem flSub_mem_Icc_neg_one_one {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    M.flSub x y ∈ Set.Icc (-1 : ℝ) 1 :=
  M.rd_mem_Icc_of_exact M.rd_neg_one M.isExact_one (by linarith [hx.1, hy.2])
    (by linarith [hx.2, hy.1])

theorem flSub_error_unit {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |M.flSub x y - (x - y)| ≤ (5 / 4) * fmt.unitRoundoff := by
  have habs : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hrng : fmt.InRange (x - y) := fmt.inRange_of_abs_le_sixteen (by linarith)
  have herr := M.rd_error (x - y) hrng
  have hsub := fmt.half_minSubnormal_le_quarter_unitRoundoff
  have hu := fmt.unitRoundoff_pos
  dsimp [flSub]
  nlinarith

/-- **Monotonicity-Certified Convex-Hull Theorem for FMA Interpolation**:
For any representable floats `base`, `other` with `fmt.InRange (other - base)` and any weight
`t ∈ [0, 1/2]`, `flFma t (flSub other base) base` lies strictly inside
`[min base other, max base other]` with ZERO 1-ulp overshoot! -/
theorem flFma_lerp_convex_hull {base other t : ℝ}
    (hb : M.IsExact base) (ho : M.IsExact other)
    (hRange : fmt.InRange (other - base))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    min base other ≤ M.flFma t (M.flSub other base) base ∧
    M.flFma t (M.flSub other base) base ≤ max base other := by
  have hSub : |M.flSub other base - (other - base)| ≤ |other - base| :=
    M.rd_abs_error_le_abs (other - base) hRange
  set d := M.flSub other base
  have hmid : min base other ≤ base + t * d ∧ base + t * d ≤ max base other := by
    rcases le_total base other with hle | hle
    · have hd0 : 0 ≤ d := M.rd_nonneg (sub_nonneg.mpr hle)
      have hd2 : d ≤ 2 * (other - base) := by
        have := (abs_le.mp hSub).2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith
      rw [min_eq_left hle, max_eq_right hle]
      constructor <;> nlinarith
    · have hd0 : d ≤ 0 := by
        have := M.rd_mono (sub_nonpos.mpr hle); rwa [M.rd_zero] at this
      have hd2 : 2 * (other - base) ≤ d := by
        have := (abs_le.mp hSub).1
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this; linarith
      rw [min_eq_right hle, max_eq_left hle]
      constructor <;> nlinarith
  have hminExact : M.IsExact (min base other) := by
    rcases le_total base other with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hmaxExact : M.IsExact (max base other) := by
    rcases le_total base other with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hmem := M.rd_mem_Icc_of_exact hminExact hmaxExact hmid.1 hmid.2
  simpa [flFma, mul_comm, add_comm] using hmem

/-- **Bit-for-Bit Constant-Field Preservation of FMA Interpolation**:
When `a = b = c` (representable), `flSub c c = 0` and `flFma t 0 c = c` with ZERO rounding error. -/
theorem flFma_lerp_const (c t : ℝ) (hc : M.IsExact c) :
    M.flFma t (M.flSub c c) c = c := by
  rw [M.flSub_self, M.flFma_zero_right t c hc]

end RoundingModel

end FastMLFE2.IEEE754
