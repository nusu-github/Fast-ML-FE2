import FastMLFE2.IEEE754.Pathologies
import FastMLFE2.Multilevel

namespace FastMLFE2.IEEE754

/-!
# Certified Scale-Invariant IEEE 754 Safe Solver

Formalizes and verifies the ideal floating-point algorithm in `evaluation/cpp/solver.hpp`
and `evaluation/src/fastmlfe2_eval/estimator/_gpu.py`:
1. **Exactness of the Signed-Ratio 3-Lerp Tree**: `SignedWeight` models the IEEE 754 sign bit
   (`std::signbit`, including `-0.0` when `wa = 0 < wb`) plus magnitude `weight ∈ [0, 1/2]`.
   `lerpTree4` equals the exact 4-neighbor weighted mean (`GridData.localCtx.foregroundMean`).
2. **Unconditional Overflow / Underflow / Subnormal Safety** across FP16, BF16, FP32, FP64:
   - Max-scaled weight sum `U ∈ [1, 8] ⊆ fmt.InNormalRange`.
   - Dual-regime Sherman-Morrison gains (`hi ≤ Ω/16` vs `hi > Ω/16`) are algebraically identical
     and overflow-free all the way to `hi = Ω`.
3. **Bit-for-Bit Constant-Field Invariance & Strict Convex-Hull Preservation**:
   - `flLerpTree4_const` and `flSafeStep_const`: `I = F_j = B_j = c ⇒ r = 0` and
     `flSafeStep = (c, c)` with **zero** rounding error.
   - `flSignedLerp_convex_hull` and `flLerpTree4_convex_hull`: strict `[min, max]` containment.
4. **End-to-End Uniform-in-`ε_r` Forward Error Bound (`O(u)`)**:
   - Concrete component bounds `flSignedLerp_error`, `flLerpTree4_error`,
     `flFactoredResidual_error`, and dual-regime `flGains_error` composed into the master theorem
     `flSafeStep_end_to_end_error` — completely independent of `κ₂(M) = 1 + q(α)/s`!
   - Lifted through `gridSupDist_clampedGridStep_le` (`5/4`-Lipschitz) and `gridSupDist_resize_le`
     for genuine multi-iteration & multilevel IEEE 754 accuracy.
-/

/-! ### 1. Exact Signed-Ratio 3-Lerp Tree & Grid Bridge -/

/-- IEEE 754 signed interpolation weight: `useB` models `std::signbit(st)` (faithfully preserving
`-0.0` when `wa = 0 < wb`), and `weight` models `|st| ∈ [0, 1/2]`. -/
structure SignedWeight where
  useB : Bool
  weight : ℝ

/-- Effective interpolation weight placed on endpoint `b` (`(1 - t)·a + t·b`). -/
def SignedWeight.effWeight (sw : SignedWeight) : ℝ :=
  if sw.useB then 1 - sw.weight else sw.weight

/-- Signed interpolation ratio choosing the heavier endpoint as base (`weight ∈ [0, 1/2]`). -/
noncomputable def signedRatio (wa wb : ℝ) : SignedWeight :=
  if wa + wb = 0 then ⟨false, 1 / 2⟩
  else if wb ≤ wa then ⟨false, wb / (wa + wb)⟩
  else ⟨true, wa / (wa + wb)⟩

/-- Exact real signed linear interpolation matching `signed_lerp` in C++/CUDA. -/
def signedLerp (a b : ℝ) (sw : SignedWeight) : ℝ :=
  if sw.useB then b + sw.weight * (a - b) else a + sw.weight * (b - a)

theorem signedLerp_eq_affine (a b : ℝ) (sw : SignedWeight) :
    signedLerp a b sw = (1 - sw.effWeight) * a + sw.effWeight * b := by
  unfold signedLerp SignedWeight.effWeight
  cases sw.useB <;> simp <;> ring

/-- Four-neighbor weighted mean via the 3-lerp binary tree. -/
noncomputable def lerpTree4 (w0 w1 w2 w3 v0 v1 v2 v3 : ℝ) : ℝ :=
  signedLerp (signedLerp v0 v1 (signedRatio w0 w1))
             (signedLerp v2 v3 (signedRatio w2 w3))
             (signedRatio (w0 + w1) (w2 + w3))

theorem signedRatio_weight_mem {wa wb : ℝ} (ha : 0 ≤ wa) (hb : 0 ≤ wb) :
    0 ≤ (signedRatio wa wb).weight ∧ (signedRatio wa wb).weight ≤ 1 / 2 := by
  unfold signedRatio
  split_ifs with h0 hle
  · norm_num
  · have hpos : 0 < wa + wb := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    exact ⟨div_nonneg hb (le_of_lt hpos), (div_le_iff₀ hpos).mpr (by linarith)⟩
  · have hpos : 0 < wa + wb := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    exact ⟨div_nonneg ha (le_of_lt hpos), (div_le_iff₀ hpos).mpr (by linarith)⟩

theorem signedRatio_scale_inv {wa wb s : ℝ} (hs : 0 < s) :
    signedRatio (s * wa) (s * wb) = signedRatio wa wb := by
  have hsne : s ≠ 0 := ne_of_gt hs
  unfold signedRatio
  have hsum : s * wa + s * wb = s * (wa + wb) := by ring
  have hzero : (s * wa + s * wb = 0) ↔ (wa + wb = 0) := by
    rw [hsum, mul_eq_zero]; simp [hsne]
  have hle : (s * wb ≤ s * wa) ↔ (wb ≤ wa) := mul_le_mul_iff_right₀ hs
  by_cases h0 : wa + wb = 0
  · rw [if_pos (hzero.mpr h0), if_pos h0]
  · rw [if_neg (mt hzero.mp h0), if_neg h0]
    by_cases hl : wb ≤ wa
    · rw [if_pos (hle.mpr hl), if_pos hl, hsum]; congr 1; field_simp [hsne]
    · rw [if_neg (mt hle.mp hl), if_neg hl, hsum]; congr 1; field_simp [hsne]

theorem signedLerp_eq_weighted_avg {wa wb : ℝ} (hne : wa + wb ≠ 0) (a b : ℝ) :
    signedLerp a b (signedRatio wa wb) = (wa * a + wb * b) / (wa + wb) := by
  by_cases hle : wb ≤ wa
  · simp [signedRatio, signedLerp, hne, hle]; field_simp [hne]; ring
  · simp [signedRatio, signedLerp, hne, hle]; field_simp [hne]; ring

/-- **Exact Equivalence**: for any four weights with nonzero pair sums and total sum, the
signed-ratio 3-lerp tree computes the exact weighted mean `(∑ w_j v_j) / (∑ w_j)` over `ℝ`. -/
theorem lerpTree4_eq_weightedMean {w0 w1 w2 w3 : ℝ}
    (h01 : w0 + w1 ≠ 0) (h23 : w2 + w3 ≠ 0) (htot : (w0 + w1) + (w2 + w3) ≠ 0)
    (v0 v1 v2 v3 : ℝ) :
    lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3 =
      (w0 * v0 + w1 * v1 + w2 * v2 + w3 * v3) / (w0 + w1 + w2 + w3) := by
  unfold lerpTree4
  rw [signedLerp_eq_weighted_avg h01, signedLerp_eq_weighted_avg h23,
      signedLerp_eq_weighted_avg htot]
  have htot' : w0 + w1 + w2 + w3 ≠ 0 := by simpa [add_assoc] using htot
  field_simp [h01, h23, htot']; ring

/-- Direct bridge connecting `lerpTree4` to `GridData.localCtx`'s exact `foregroundMean`. -/
theorem lerpTree4_eq_grid_foregroundMean {h w : ℕ} {data : GridData h w}
    (ha : GridAssumptions data) (s : GridState h w) (p : Pixel h w) :
    let ctx := data.localCtx s p
    lerpTree4 (ctx.neighborWeight .left) (ctx.neighborWeight .right)
              (ctx.neighborWeight .up) (ctx.neighborWeight .down)
              (ctx.fgNeighbor .left) (ctx.fgNeighbor .right)
              (ctx.fgNeighbor .up) (ctx.fgNeighbor .down) =
      ctx.foregroundMean := by
  intro ctx
  haveI : CoreMathAssumptions ctx := data.coreAssumptions ha s p
  have hl := ctx.neighborWeight_pos .left
  have hr := ctx.neighborWeight_pos .right
  have hu := ctx.neighborWeight_pos .up
  have hd := ctx.neighborWeight_pos .down
  rw [lerpTree4_eq_weightedMean (by linarith) (by linarith) (by linarith)]
  have hsum : ∀ f : Direction4 → ℝ,
      ∑ d : Direction4, f d = f .left + f .right + f .up + f .down := by
    intro f
    have : (Finset.univ : Finset Direction4) = {.left, .right, .up, .down} := rfl
    rw [this]; simp [add_assoc]
  simp only [LocalContext.foregroundMean, LocalContext.foregroundSum, LocalContext.totalWeight,
    hsum]

/-! ### 2. Unconditional Range Safety (Zero Overflow, Zero Underflow, Zero Subnormal Division) -/

/-- Max-scaled weight sum `U = ∑_j (ε/hi + t_j/hi)` always lies in `[1, 8] ⊆ fmt.InNormalRange`
for EVERY IEEE 754 format (FP16, BF16, FP32, FP64) and EVERY finite `ε ≥ 0`, `t_j ≥ 0` with
`hi = max(ε, max t_j) > 0`. -/
theorem maxScaled_weightSum_inNormalRange (fmt : FloatFormat)
    {eps t0 t1 t2 t3 : ℝ} (heps : 0 ≤ eps)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3)
    (hhi : 0 < max eps (max (max t0 t1) (max t2 t3))) :
    let hi := max eps (max (max t0 t1) (max t2 t3))
    let U := (eps / hi + t0 / hi) + (eps / hi + t1 / hi) +
             (eps / hi + t2 / hi) + (eps / hi + t3 / hi)
    (1 : ℝ) ≤ U ∧ U ≤ 8 ∧ fmt.InNormalRange U := by
  intro hi U
  have hge_eps : eps ≤ hi := le_max_left _ _
  have hge_t0 : t0 ≤ hi :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hge_t1 : t1 ≤ hi :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hge_t2 : t2 ≤ hi :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hge_t3 : t3 ≤ hi :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hd_eps : eps / hi ≤ 1 := (div_le_one hhi).mpr hge_eps
  have hd_t0 : t0 / hi ≤ 1 := (div_le_one hhi).mpr hge_t0
  have hd_t1 : t1 / hi ≤ 1 := (div_le_one hhi).mpr hge_t1
  have hd_t2 : t2 / hi ≤ 1 := (div_le_one hhi).mpr hge_t2
  have hd_t3 : t3 / hi ≤ 1 := (div_le_one hhi).mpr hge_t3
  have hn_eps : 0 ≤ eps / hi := div_nonneg heps (le_of_lt hhi)
  have hn_t0 : 0 ≤ t0 / hi := div_nonneg ht0 (le_of_lt hhi)
  have hn_t1 : 0 ≤ t1 / hi := div_nonneg ht1 (le_of_lt hhi)
  have hn_t2 : 0 ≤ t2 / hi := div_nonneg ht2 (le_of_lt hhi)
  have hn_t3 : 0 ≤ t3 / hi := div_nonneg ht3 (le_of_lt hhi)
  have hlo : (1 : ℝ) ≤ U := by
    have hne : hi ≠ 0 := ne_of_gt hhi
    have hcases : hi = eps ∨ hi = t0 ∨ hi = t1 ∨ hi = t2 ∨ hi = t3 := by
      dsimp [hi]
      rcases max_choice eps (max (max t0 t1) (max t2 t3)) with h | h
      · exact Or.inl h
      · rcases max_choice (max t0 t1) (max t2 t3) with h' | h'
        · rcases max_choice t0 t1 with h'' | h''
          · exact Or.inr (Or.inl (h.trans (h'.trans h'')))
          · exact Or.inr (Or.inr (Or.inl (h.trans (h'.trans h''))))
        · rcases max_choice t2 t3 with h'' | h''
          · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (h'.trans h'')))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (h'.trans h'')))))
    rcases hcases with he | he | he | he | he
    · have : eps / hi = 1 := by rw [← he]; exact div_self hne
      dsimp [U]; linarith
    · have : t0 / hi = 1 := by rw [← he]; exact div_self hne
      dsimp [U]; linarith
    · have : t1 / hi = 1 := by rw [← he]; exact div_self hne
      dsimp [U]; linarith
    · have : t2 / hi = 1 := by rw [← he]; exact div_self hne
      dsimp [U]; linarith
    · have : t3 / hi = 1 := by rw [← he]; exact div_self hne
      dsimp [U]; linarith
  have hhiU : U ≤ 8 := by dsimp [U]; linarith
  refine ⟨hlo, hhiU, ?_, ?_⟩
  · rw [abs_of_pos (by linarith)]; linarith [fmt.minNormal_le_quarter]
  · rw [abs_of_pos (by linarith)]; linarith [fmt.sixteen_le_maxFinite]

/-- **Unconditional Sherman-Morrison Denominator Safety**:
- Low/medium branch (`hi ≤ Ω/16`, `U ∈ [1, 8]`): `D = hi * U + q(α) ∈ [1/2, Ω]` is normal and
  `1 / D ∈ (0, 2]` never overflows!
- High-weight branch (`hi > Ω/16`, `U ∈ [1, 8]`): `Ds = U + q(α)/hi ∈ [1, 9]` is normal and
  `(α / hi) / Ds = α / (hi * U + q(α))` identically without overflowing `hi * U`! -/
theorem shermanMorrison_dual_regime_safe (fmt : FloatFormat) {α hi U : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hhi0 : 0 < hi) (hU1 : 1 ≤ U) (hU8 : U ≤ 8) :
    (hi ≤ fmt.maxFinite / 16 →
      fmt.InNormalRange (hi * U + qAlpha α) ∧
      fmt.InRange (1 / (hi * U + qAlpha α))) ∧
    (fmt.maxFinite / 16 < hi →
      fmt.InNormalRange (U + qAlpha α / hi) ∧
      (α / hi) / (U + qAlpha α / hi) = α / (hi * U + qAlpha α)) := by
  have hqlo := half_le_qAlpha α
  have hqhi := qAlpha_le_one hα0 hα1
  have hmn := fmt.minNormal_le_quarter
  have hmx := fmt.sixteen_le_maxFinite
  constructor
  · intro hle
    have hDlo : (1 : ℝ) / 2 ≤ hi * U + qAlpha α := by nlinarith
    have hDhi : hi * U + qAlpha α ≤ fmt.maxFinite := by nlinarith
    refine ⟨⟨by rw [abs_of_pos (by linarith)]; linarith,
             by rw [abs_of_pos (by linarith)]; exact hDhi⟩, ?_⟩
    rw [FloatFormat.InRange, abs_of_pos (by positivity)]
    have hinv : 1 / (hi * U + qAlpha α) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · intro hgt
    have hhi1 : 1 < hi := by linarith
    have hqdiv0 : 0 < qAlpha α / hi := by positivity
    have hqdiv1 : qAlpha α / hi ≤ 1 := by rw [div_le_one hhi0]; linarith
    refine ⟨⟨by rw [abs_of_pos (by linarith)]; linarith,
             by rw [abs_of_pos (by linarith)]; linarith⟩, ?_⟩
    have hhine : hi ≠ 0 := ne_of_gt hhi0
    have hd1 : U + qAlpha α / hi ≠ 0 := by linarith
    have hd2 : hi * U + qAlpha α ≠ 0 := by nlinarith
    field_simp [hhine, hd1, hd2]

/-! ### 3. Floating-Point Safe Solver: Constant Invariance & Full 4-Neighbor Convex Hull -/

section FlSolver

variable {fmt : FloatFormat} (M : RoundingModel fmt)

/-- Floating-point signed linear interpolation matching C++/CUDA `signed_lerp`. -/
def flSignedLerp (a b : ℝ) (sw : SignedWeight) : ℝ :=
  if sw.useB then M.flFma sw.weight (M.flSub a b) b else M.flFma sw.weight (M.flSub b a) a

/-- Floating-point 3-lerp binary tree for 4 neighbors. -/
def flLerpTree4 (v0 v1 v2 v3 : ℝ) (t01 t23 t0123 : SignedWeight) : ℝ :=
  flSignedLerp M (flSignedLerp M v0 v1 t01) (flSignedLerp M v2 v3 t23) t0123

/-- Floating-point `q(α) = fma(α, α, α1 * α1)`. -/
def flQAlpha (α α1 : ℝ) : ℝ := M.flFma α α (M.flMul α1 α1)

/-- Floating-point Sherman-Morrison gains in the low/medium weight regime (`hi ≤ Ω / 16`). -/
noncomputable def flGainsLow (α α1 hi flU : ℝ) : ℝ × ℝ :=
  let invD := M.flDiv 1 (M.flFma hi flU (flQAlpha M α α1))
  (M.flMul α invD, M.flMul α1 invD)

/-- Floating-point Sherman-Morrison gains in the huge-weight regime (`hi > Ω / 16`). -/
noncomputable def flGainsHigh (α α1 hi flU : ℝ) : ℝ × ℝ :=
  let invDs := M.flDiv 1 (M.flAdd flU (M.flDiv (flQAlpha M α α1) hi))
  (M.flMul (M.flDiv α hi) invDs, M.flMul (M.flDiv α1 hi) invDs)

/-- Dual-regime overflow-free Sherman-Morrison gains matching C++/CUDA `solver.hpp`. -/
noncomputable def flGains (α α1 hi flU : ℝ) : ℝ × ℝ :=
  if hi ≤ fmt.maxFinite / 16 then flGainsLow M α α1 hi flU else flGainsHigh M α α1 hi flU

/-- Floating-point factored residual `fma(α, flSub I μF, flMul α1 (flSub I μB))`. -/
def flFactoredResidual (α α1 img muF muB : ℝ) : ℝ :=
  M.flFma α (M.flSub img muF) (M.flMul α1 (M.flSub img muB))

/-- Floating-point ideal Sherman-Morrison local update (branchless, NaN-safe clamp). -/
def flSafeStep (α α1 img muF muB gF gB : ℝ) : LocalUnknown :=
  let r := flFactoredResidual M α α1 img muF muB
  clamp01 (mkLocalUnknown (M.flFma gF r muF) (M.flFma gB r muB))

theorem flSignedLerp_isExact (a b : ℝ) (sw : SignedWeight) :
    M.IsExact (flSignedLerp M a b sw) := by
  unfold flSignedLerp; split_ifs <;> exact M.isExact_rd _

theorem flSignedLerp_const (c : ℝ) (sw : SignedWeight) (hc : M.IsExact c) :
    flSignedLerp M c c sw = c := by
  unfold flSignedLerp; split_ifs <;> exact M.flFma_lerp_const c _ hc

theorem flLerpTree4_const (c : ℝ) (t01 t23 t0123 : SignedWeight) (hc : M.IsExact c) :
    flLerpTree4 M c c c c t01 t23 t0123 = c := by
  simp only [flLerpTree4, flSignedLerp_const M c _ hc]

/-- **Bit-for-Bit Constant-Field Invariance of the Ideal Safe Solver**:
On ANY constant representable field `I = F_j = B_j = c ∈ [0, 1]`, for ANY `α, α1, gF, gB, t_*`
(even when `α + fl(1 - α) ≠ 1` in IEEE 754!), `flFactoredResidual = 0` and
`flSafeStep = (c, c)` with **ZERO** floating-point drift! -/
theorem flSafeStep_const {c : ℝ} (hc : M.IsExact c) (hcMem : c ∈ Set.Icc (0 : ℝ) 1)
    (α α1 gF gB : ℝ) (t01 t23 t0123 : SignedWeight) :
    let mu := flLerpTree4 M c c c c t01 t23 t0123
    flFactoredResidual M α α1 c mu mu = 0 ∧
    flSafeStep M α α1 c mu mu gF gB = mkLocalUnknown c c := by
  intro mu
  have hmu : mu = c := flLerpTree4_const M c t01 t23 t0123 hc
  have hr : flFactoredResidual M α α1 c mu mu = 0 := by
    rw [hmu]
    simp [flFactoredResidual, RoundingModel.flSub_self, RoundingModel.flMul, RoundingModel.flFma,
      M.rd_zero]
  refine ⟨hr, ?_⟩
  dsimp only [flSafeStep]
  rw [hr, hmu, M.flFma_zero_right gF c hc, M.flFma_zero_right gB c hc]
  exact clamp01_eq_self_of_mem (by simpa using hcMem) (by simpa using hcMem)

/-- **Strict Convex-Hull Preservation of `flSignedLerp`** (unconditional: no extra `flSub`
hypothesis needed thanks to `RoundingModel.rd_abs_error_le_abs`). -/
theorem flSignedLerp_convex_hull {a b : ℝ} {sw : SignedWeight}
    (ha : M.IsExact a) (hb : M.IsExact b) (hRange : fmt.InRange (b - a))
    (hw0 : 0 ≤ sw.weight) (hw1 : sw.weight ≤ 1 / 2) :
    min a b ≤ flSignedLerp M a b sw ∧ flSignedLerp M a b sw ≤ max a b := by
  unfold flSignedLerp
  split_ifs
  · have hRange' : fmt.InRange (a - b) := by rw [FloatFormat.InRange, abs_sub_comm]; exact hRange
    simpa [min_comm, max_comm] using M.flFma_lerp_convex_hull hb ha hRange' hw0 hw1
  · exact M.flFma_lerp_convex_hull ha hb hRange hw0 hw1

/-- **Full 4-Neighbor Strict Convex-Hull Preservation of `flLerpTree4`**:
Using `rd_idem`, leaf outputs are exact floats and lie inside `[min(v0..v3), max(v0..v3)]`,
so the root `flSignedLerp` stays strictly inside `[min(v0..v3), max(v0..v3)]` with ZERO
1-ulp overshoot! -/
theorem flLerpTree4_convex_hull {v0 v1 v2 v3 : ℝ} {t01 t23 t0123 : SignedWeight}
    (h0 : M.IsExact v0) (h1 : M.IsExact v1) (h2 : M.IsExact v2) (h3 : M.IsExact v3)
    (hRange : fmt.InRange (max (max v0 v1) (max v2 v3) - min (min v0 v1) (min v2 v3)))
    (hw01 : 0 ≤ t01.weight ∧ t01.weight ≤ 1 / 2)
    (hw23 : 0 ≤ t23.weight ∧ t23.weight ≤ 1 / 2)
    (hw0123 : 0 ≤ t0123.weight ∧ t0123.weight ≤ 1 / 2) :
    min (min v0 v1) (min v2 v3) ≤ flLerpTree4 M v0 v1 v2 v3 t01 t23 t0123 ∧
    flLerpTree4 M v0 v1 v2 v3 t01 t23 t0123 ≤ max (max v0 v1) (max v2 v3) := by
  set lo := min (min v0 v1) (min v2 v3)
  set hi := max (max v0 v1) (max v2 v3)
  have hRngSub : ∀ x y : ℝ, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → fmt.InRange (y - x) := by
    intro x y hx1 hx2 hy1 hy2
    have hlo_hi : lo ≤ hi :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _)
        (le_max_left _ _)))
    have habs : |y - x| ≤ hi - lo := by rw [abs_le]; constructor <;> linarith
    have hr : hi - lo ≤ fmt.maxFinite := by
      have := hRange; rw [FloatFormat.InRange, abs_of_nonneg (sub_nonneg.mpr hlo_hi)] at this
      exact this
    exact habs.trans hr
  have hv0 : lo ≤ v0 ∧ v0 ≤ hi :=
    ⟨le_trans (min_le_left _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_left _ _)⟩
  have hv1 : lo ≤ v1 ∧ v1 ≤ hi :=
    ⟨le_trans (min_le_left _ _) (min_le_right _ _), le_trans (le_max_right _ _) (le_max_left _ _)⟩
  have hv2 : lo ≤ v2 ∧ v2 ≤ hi :=
    ⟨le_trans (min_le_right _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hv3 : lo ≤ v3 ∧ v3 ≤ hi :=
    ⟨le_trans (min_le_right _ _) (min_le_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h01 := flSignedLerp_convex_hull M h0 h1 (hRngSub _ _ hv0.1 hv0.2 hv1.1 hv1.2) hw01.1 hw01.2
  have h23 := flSignedLerp_convex_hull M h2 h3 (hRngSub _ _ hv2.1 hv2.2 hv3.1 hv3.2) hw23.1 hw23.2
  have hm01 : lo ≤ flSignedLerp M v0 v1 t01 ∧ flSignedLerp M v0 v1 t01 ≤ hi :=
    ⟨le_trans (min_le_left _ _) h01.1, le_trans h01.2 (le_max_left _ _)⟩
  have hm23 : lo ≤ flSignedLerp M v2 v3 t23 ∧ flSignedLerp M v2 v3 t23 ≤ hi :=
    ⟨le_trans (min_le_right _ _) h23.1, le_trans h23.2 (le_max_right _ _)⟩
  have hroot := flSignedLerp_convex_hull M
    (flSignedLerp_isExact M v0 v1 t01) (flSignedLerp_isExact M v2 v3 t23)
    (hRngSub _ _ hm01.1 hm01.2 hm23.1 hm23.2) hw0123.1 hw0123.2
  exact ⟨le_trans (le_min hm01.1 hm23.1) hroot.1, le_trans hroot.2 (max_le hm01.2 hm23.2)⟩

/-! ### 4. Concrete End-to-End `O(u)` Forward Error Bounds (Uniform in `ε_r`) -/

/-- Concrete `O(u)` forward rounding error of `flSignedLerp` on `[0, 1]` inputs. -/
theorem flSignedLerp_error {a b : ℝ} {sw : SignedWeight}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hw0 : 0 ≤ sw.weight) (hw1 : sw.weight ≤ 1 / 2) :
    |flSignedLerp M a b sw - signedLerp a b sw| ≤ (9 / 4) * fmt.unitRoundoff := by
  have hu := fmt.unitRoundoff_pos
  have hu4 := fmt.unitRoundoff_le_quarter
  have hsub := fmt.half_minSubnormal_le_quarter_unitRoundoff
  have hstep : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |M.flFma sw.weight (M.flSub y x) x - (x + sw.weight * (y - x))| ≤
        (9 / 4) * fmt.unitRoundoff := by
    intro x y hx hy
    have hdErr := M.flSub_error_unit hy hx
    set d := M.flSub y x
    have hpre : |sw.weight * d + x - (x + sw.weight * (y - x))| ≤ (5 / 8) * fmt.unitRoundoff := by
      have hid : sw.weight * d + x - (x + sw.weight * (y - x)) = sw.weight * (d - (y - x)) := by
        ring
      rw [hid, abs_mul, abs_of_nonneg hw0]
      nlinarith
    have hex : |x + sw.weight * (y - x)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hval : |sw.weight * d + x| ≤ 37 / 32 := by
      have htri : |sw.weight * d + x| ≤
          |sw.weight * d + x - (x + sw.weight * (y - x))| + |x + sw.weight * (y - x)| := by
        simpa using abs_add_le (sw.weight * d + x - (x + sw.weight * (y - x)))
          (x + sw.weight * (y - x))
      nlinarith
    have hrng : fmt.InRange (sw.weight * d + x) := fmt.inRange_of_abs_le_sixteen (by linarith)
    have hrd := M.rd_error (sw.weight * d + x) hrng
    have htri : |M.flFma sw.weight d x - (x + sw.weight * (y - x))| ≤
        |M.rd (sw.weight * d + x) - (sw.weight * d + x)| +
        |sw.weight * d + x - (x + sw.weight * (y - x))| := by
      simpa [RoundingModel.flFma] using
        abs_add_le (M.rd (sw.weight * d + x) - (sw.weight * d + x))
          (sw.weight * d + x - (x + sw.weight * (y - x)))
    nlinarith
  unfold flSignedLerp signedLerp
  split_ifs
  · exact hstep b a hb ha
  · exact hstep a b ha hb

/-- Concrete `O(u)` forward error of the full 4-neighbor `flLerpTree4` against the exact weighted
mean `lerpTree4`, completely independent of the weight dynamic range `w_max / w_min`! -/
theorem flLerpTree4_error {w0 w1 w2 w3 v0 v1 v2 v3 eW : ℝ} {t01 t23 t0123 : SignedWeight}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (h01 : 0 < w0 + w1) (h23 : 0 < w2 + w3)
    (hv0 : v0 ∈ Set.Icc (0 : ℝ) 1) (hv1 : v1 ∈ Set.Icc (0 : ℝ) 1)
    (hv2 : v2 ∈ Set.Icc (0 : ℝ) 1) (hv3 : v3 ∈ Set.Icc (0 : ℝ) 1)
    (he0 : M.IsExact v0) (he1 : M.IsExact v1) (he2 : M.IsExact v2) (he3 : M.IsExact v3)
    (hw01 : 0 ≤ t01.weight ∧ t01.weight ≤ 1 / 2)
    (hw23 : 0 ≤ t23.weight ∧ t23.weight ≤ 1 / 2)
    (hw0123 : 0 ≤ t0123.weight ∧ t0123.weight ≤ 1 / 2)
    (hW01 : |t01.effWeight - w1 / (w0 + w1)| ≤ eW)
    (hW23 : |t23.effWeight - w3 / (w2 + w3)| ≤ eW)
    (hW0123 : |t0123.effWeight - (w2 + w3) / ((w0 + w1) + (w2 + w3))| ≤ eW) :
    |flLerpTree4 M v0 v1 v2 v3 t01 t23 t0123 - lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3| ≤
      (9 / 2) * fmt.unitRoundoff + 2 * eW := by
  have heW : 0 ≤ eW := le_trans (abs_nonneg _) hW01
  have hRng01 : fmt.InRange (v1 - v0) :=
    fmt.inRange_of_abs_le_sixteen
      (by rw [abs_le]; constructor <;> linarith [hv0.1, hv0.2, hv1.1, hv1.2])
  have hRng23 : fmt.InRange (v3 - v2) :=
    fmt.inRange_of_abs_le_sixteen
      (by rw [abs_le]; constructor <;> linarith [hv2.1, hv2.2, hv3.1, hv3.2])
  have hch01 := flSignedLerp_convex_hull M he0 he1 hRng01 hw01.1 hw01.2
  have hch23 := flSignedLerp_convex_hull M he2 he3 hRng23 hw23.1 hw23.2
  have hm01 : flSignedLerp M v0 v1 t01 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (le_min hv0.1 hv1.1) hch01.1, le_trans hch01.2 (max_le hv0.2 hv1.2)⟩
  have hm23 : flSignedLerp M v2 v3 t23 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (le_min hv2.1 hv3.1) hch23.1, le_trans hch23.2 (max_le hv2.2 hv3.2)⟩
  have hpairErr : ∀ (wa wb a b : ℝ) (sw : SignedWeight),
      0 ≤ wa → 0 ≤ wb → 0 < wa + wb →
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ sw.weight → sw.weight ≤ 1 / 2 →
      |sw.effWeight - wb / (wa + wb)| ≤ eW →
      |flSignedLerp M a b sw - signedLerp a b (signedRatio wa wb)| ≤
        (9 / 4) * fmt.unitRoundoff + eW := by
    intro wa wb a b sw hwa hwb hab ha hb hsw0 hsw1 hswE
    have hfl := flSignedLerp_error M ha hb hsw0 hsw1
    have hex : signedLerp a b sw - signedLerp a b (signedRatio wa wb) =
        (sw.effWeight - wb / (wa + wb)) * (b - a) := by
      rw [signedLerp_eq_affine, signedLerp_eq_weighted_avg (ne_of_gt hab)]
      field_simp [ne_of_gt hab]; ring
    have hba : |b - a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hwt : |signedLerp a b sw - signedLerp a b (signedRatio wa wb)| ≤ eW := by
      rw [hex, abs_mul]; nlinarith [abs_nonneg (sw.effWeight - wb / (wa + wb)), abs_nonneg (b - a)]
    have htri := abs_add_le (flSignedLerp M a b sw - signedLerp a b sw)
      (signedLerp a b sw - signedLerp a b (signedRatio wa wb))
    have heq : flSignedLerp M a b sw - signedLerp a b sw +
        (signedLerp a b sw - signedLerp a b (signedRatio wa wb)) =
        flSignedLerp M a b sw - signedLerp a b (signedRatio wa wb) := by ring
    rw [heq] at htri; linarith
  have heL := hpairErr w0 w1 v0 v1 t01 h0 h1 h01 hv0 hv1 hw01.1 hw01.2 hW01
  have heR := hpairErr w2 w3 v2 v3 t23 h2 h3 h23 hv2 hv3 hw23.1 hw23.2 hW23
  have hrootFl := flSignedLerp_error M hm01 hm23 hw0123.1 hw0123.2
  set flA := flSignedLerp M v0 v1 t01
  set flB := flSignedLerp M v2 v3 t23
  set exA := signedLerp v0 v1 (signedRatio w0 w1)
  set exB := signedLerp v2 v3 (signedRatio w2 w3)
  have hexA_mem : exA ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [exA]; rw [signedLerp_eq_weighted_avg (ne_of_gt h01)]
    exact ⟨div_nonneg (by nlinarith [hv0.1, hv1.1]) (le_of_lt h01),
           (div_le_one h01).mpr (by nlinarith [hv0.2, hv1.2])⟩
  have hexB_mem : exB ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [exB]; rw [signedLerp_eq_weighted_avg (ne_of_gt h23)]
    exact ⟨div_nonneg (by nlinarith [hv2.1, hv3.1]) (le_of_lt h23),
           (div_le_one h23).mpr (by nlinarith [hv2.2, hv3.2])⟩
  have htot : 0 < (w0 + w1) + (w2 + w3) := by linarith
  set p := (w2 + w3) / ((w0 + w1) + (w2 + w3))
  have hp0 : 0 ≤ p := div_nonneg (le_of_lt h23) (le_of_lt htot)
  have hp1 : p ≤ 1 := (div_le_one htot).mpr (by linarith)
  have hp_eff : t0123.effWeight ∈ Set.Icc (0 : ℝ) 1 := by
    unfold SignedWeight.effWeight
    cases t0123.useB <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      constructor <;> linarith [hw0123.1, hw0123.2]
  have hdecomp :
      signedLerp flA flB t0123 - lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3 =
      (1 - t0123.effWeight) * (flA - exA) + t0123.effWeight * (flB - exB) +
        (t0123.effWeight - p) * (exB - exA) := by
    dsimp [lerpTree4, exA, exB, p]
    rw [signedLerp_eq_affine, signedLerp_eq_weighted_avg (ne_of_gt htot)]
    field_simp [ne_of_gt htot]; ring
  have hba : |exB - exA| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hexA_mem.1, hexA_mem.2, hexB_mem.1, hexB_mem.2]
  have h1 : |(1 - t0123.effWeight) * (flA - exA)| ≤
      (1 - t0123.effWeight) * ((9 / 4) * fmt.unitRoundoff + eW) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp_eff.2)]
    exact mul_le_mul_of_nonneg_left heL (sub_nonneg.mpr hp_eff.2)
  have h2 : |t0123.effWeight * (flB - exB)| ≤
      t0123.effWeight * ((9 / 4) * fmt.unitRoundoff + eW) := by
    rw [abs_mul, abs_of_nonneg hp_eff.1]
    exact mul_le_mul_of_nonneg_left heR hp_eff.1
  have h3 : |(t0123.effWeight - p) * (exB - exA)| ≤ eW := by
    rw [abs_mul]; nlinarith [abs_nonneg (t0123.effWeight - p), abs_nonneg (exB - exA)]
  have hmid : |signedLerp flA flB t0123 - lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3| ≤
      (9 / 4) * fmt.unitRoundoff + 2 * eW := by
    rw [hdecomp]
    calc |(1 - t0123.effWeight) * (flA - exA) + t0123.effWeight * (flB - exB) +
            (t0123.effWeight - p) * (exB - exA)|
        ≤ |(1 - t0123.effWeight) * (flA - exA) + t0123.effWeight * (flB - exB)| +
            |(t0123.effWeight - p) * (exB - exA)| := abs_add_le _ _
      _ ≤ |(1 - t0123.effWeight) * (flA - exA)| + |t0123.effWeight * (flB - exB)| +
            |(t0123.effWeight - p) * (exB - exA)| := by
            linarith [abs_add_le ((1 - t0123.effWeight) * (flA - exA))
              (t0123.effWeight * (flB - exB))]
      _ ≤ (9 / 4) * fmt.unitRoundoff + 2 * eW := by linarith
  have htri := abs_add_le (flLerpTree4 M v0 v1 v2 v3 t01 t23 t0123 - signedLerp flA flB t0123)
    (signedLerp flA flB t0123 - lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3)
  have heq : flLerpTree4 M v0 v1 v2 v3 t01 t23 t0123 - signedLerp flA flB t0123 +
      (signedLerp flA flB t0123 - lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3) =
      flLerpTree4 M v0 v1 v2 v3 t01 t23 t0123 - lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3 := by ring
  rw [heq] at htri
  dsimp [flLerpTree4] at htri hrootFl ⊢
  linarith

/-- Concrete `O(u)` forward rounding error of `flFactoredResidual`. -/
theorem flFactoredResidual_error {α img muF muB flMuF flMuB eMu : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hI : img ∈ Set.Icc (0 : ℝ) 1)
    (hflF : flMuF ∈ Set.Icc (0 : ℝ) 1) (hflB : flMuB ∈ Set.Icc (0 : ℝ) 1)
    (hErrF : |flMuF - muF| ≤ eMu) (hErrB : |flMuB - muB| ≤ eMu) :
    |flFactoredResidual M α (M.flSub 1 α) img flMuF flMuB - (img - compose α muF muB)| ≤
      eMu + (29 / 4) * fmt.unitRoundoff := by
  have hu := fmt.unitRoundoff_pos
  have hsub := fmt.half_minSubnormal_le_quarter_unitRoundoff
  set α1 := M.flSub 1 α
  set dF := M.flSub img flMuF
  set dB := M.flSub img flMuB
  set pB := M.flMul α1 dB
  have hα1_mem : α1 ∈ Set.Icc (0 : ℝ) 1 :=
    M.rd_mem_Icc_of_exact M.isExact_zero M.isExact_one (sub_nonneg.mpr hα.2) (by linarith [hα.1])
  have hα1_err : |α1 - (1 - α)| ≤ (5 / 4) * fmt.unitRoundoff :=
    M.flSub_error_unit ⟨by norm_num, le_rfl⟩ hα
  have hdF_err : |dF - (img - flMuF)| ≤ (5 / 4) * fmt.unitRoundoff :=
    M.flSub_error_unit hI hflF
  have hdB_mem : dB ∈ Set.Icc (-1 : ℝ) 1 := M.flSub_mem_Icc_neg_one_one hI hflB
  have hdB_err : |dB - (img - flMuB)| ≤ (5 / 4) * fmt.unitRoundoff :=
    M.flSub_error_unit hI hflB
  have hpB_mem : pB ∈ Set.Icc (-1 : ℝ) 1 :=
    M.rd_mem_Icc_of_exact M.rd_neg_one M.isExact_one
      (by nlinarith [hα1_mem.1, hα1_mem.2, hdB_mem.1])
      (by nlinarith [hα1_mem.1, hα1_mem.2, hdB_mem.2])
  have hpB_err : |pB - α1 * dB| ≤ (5 / 4) * fmt.unitRoundoff := by
    have habs : |α1 * dB| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hα1_mem.1]
      have hdBa : |dB| ≤ 1 := abs_le.mpr hdB_mem
      nlinarith [hα1_mem.2, abs_nonneg dB]
    have hrng : fmt.InRange (α1 * dB) := fmt.inRange_of_abs_le_sixteen (by linarith)
    have herr := M.rd_error (α1 * dB) hrng
    dsimp [pB, RoundingModel.flMul]; nlinarith
  have hdF_mem : dF ∈ Set.Icc (-1 : ℝ) 1 := M.flSub_mem_Icc_neg_one_one hI hflF
  have harg_abs : |α * dF + pB| ≤ 2 := by
    have h1 : |α * dF| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hα.1]
      have := abs_le.mpr hdF_mem; nlinarith [hα.2, abs_nonneg dF]
    have h2 : |pB| ≤ 1 := abs_le.mpr hpB_mem
    exact (abs_add_le _ _).trans (by linarith)
  have hrng_fma : fmt.InRange (α * dF + pB) := fmt.inRange_of_abs_le_sixteen (by linarith)
  have hfma_err : |M.flFma α dF pB - (α * dF + pB)| ≤ (9 / 4) * fmt.unitRoundoff := by
    have herr := M.rd_error (α * dF + pB) hrng_fma
    dsimp [RoundingModel.flFma]; nlinarith
  have hcomp_id :
      (α * dF + pB) - (img - compose α muF muB) =
      (pB - α1 * dB) + α * (dF - (img - flMuF)) + α1 * (dB - (img - flMuB)) +
      (α1 - (1 - α)) * (img - flMuB) + α * (muF - flMuF) + (1 - α) * (muB - flMuB) := by
    simp only [compose]; ring
  have hIB : |img - flMuB| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hI.1, hI.2, hflB.1, hflB.2]
  have ht1 : |α * (dF - (img - flMuF))| ≤ α * ((5 / 4) * fmt.unitRoundoff) := by
    rw [abs_mul, abs_of_nonneg hα.1]; exact mul_le_mul_of_nonneg_left hdF_err hα.1
  have ht2 : |α1 * (dB - (img - flMuB))| ≤ (5 / 4) * fmt.unitRoundoff := by
    rw [abs_mul, abs_of_nonneg hα1_mem.1]
    nlinarith [hα1_mem.2, abs_nonneg (dB - (img - flMuB))]
  have ht3 : |(α1 - (1 - α)) * (img - flMuB)| ≤ (5 / 4) * fmt.unitRoundoff := by
    rw [abs_mul]; nlinarith [abs_nonneg (α1 - (1 - α)), abs_nonneg (img - flMuB)]
  have ht4 : |α * (muF - flMuF)| ≤ α * eMu := by
    rw [abs_mul, abs_of_nonneg hα.1, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hErrF hα.1
  have ht5 : |(1 - α) * (muB - flMuB)| ≤ (1 - α) * eMu := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hα.2), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hErrB (sub_nonneg.mpr hα.2)
  have hmid : |(α * dF + pB) - (img - compose α muF muB)| ≤ eMu + 5 * fmt.unitRoundoff := by
    rw [hcomp_id]
    have := abs_add_le ((pB - α1 * dB) + α * (dF - (img - flMuF)) + α1 * (dB - (img - flMuB)) +
      (α1 - (1 - α)) * (img - flMuB) + α * (muF - flMuF)) ((1 - α) * (muB - flMuB))
    have := abs_add_le ((pB - α1 * dB) + α * (dF - (img - flMuF)) + α1 * (dB - (img - flMuB)) +
      (α1 - (1 - α)) * (img - flMuB)) (α * (muF - flMuF))
    have := abs_add_le ((pB - α1 * dB) + α * (dF - (img - flMuF)) + α1 * (dB - (img - flMuB)))
      ((α1 - (1 - α)) * (img - flMuB))
    have := abs_add_le ((pB - α1 * dB) + α * (dF - (img - flMuF))) (α1 * (dB - (img - flMuB)))
    have := abs_add_le (pB - α1 * dB) (α * (dF - (img - flMuF)))
    nlinarith [hα.2]
  have htri := abs_add_le (M.flFma α dF pB - (α * dF + pB))
    ((α * dF + pB) - (img - compose α muF muB))
  have heq : M.flFma α dF pB - (α * dF + pB) + ((α * dF + pB) - (img - compose α muF muB)) =
      flFactoredResidual M α α1 img flMuF flMuB - (img - compose α muF muB) := by
    dsimp [flFactoredResidual]; ring
  rw [heq] at htri; linarith

/-- Helper: error bound on `flQAlpha M α (M.flSub 1 α)`. -/
theorem flQAlpha_error {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |flQAlpha M α (M.flSub 1 α) - qAlpha α| ≤ 6 * fmt.unitRoundoff := by
  have hu := fmt.unitRoundoff_pos
  have hu4 := fmt.unitRoundoff_le_quarter
  have hsub := fmt.half_minSubnormal_le_quarter_unitRoundoff
  set α1 := M.flSub 1 α
  have hα1_mem : α1 ∈ Set.Icc (0 : ℝ) 1 :=
    M.rd_mem_Icc_of_exact M.isExact_zero M.isExact_one (sub_nonneg.mpr hα.2) (by linarith [hα.1])
  have hα1_err : |α1 - (1 - α)| ≤ (5 / 4) * fmt.unitRoundoff :=
    M.flSub_error_unit ⟨by norm_num, le_rfl⟩ hα
  have hsq_mem : M.flMul α1 α1 ∈ Set.Icc (0 : ℝ) 1 :=
    M.rd_mem_Icc_of_exact M.isExact_zero M.isExact_one (mul_nonneg hα1_mem.1 hα1_mem.1)
      (by nlinarith [hα1_mem.1, hα1_mem.2])
  have hsq_err : |M.flMul α1 α1 - α1 * α1| ≤ (5 / 4) * fmt.unitRoundoff := by
    have habs : |α1 * α1| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hα1_mem.1 hα1_mem.1)]; nlinarith [hα1_mem.1, hα1_mem.2]
    have herr := M.rd_error (α1 * α1) (fmt.inRange_of_abs_le_sixteen (by linarith))
    dsimp [RoundingModel.flMul]; nlinarith
  have hsq_diff : |α1 * α1 - (1 - α) ^ 2| ≤ (5 / 2) * fmt.unitRoundoff := by
    have hid : α1 * α1 - (1 - α) ^ 2 = (α1 - (1 - α)) * (α1 + (1 - α)) := by ring
    have hsum_nn : 0 ≤ α1 + (1 - α) := by linarith only [hα1_mem.1, hα.2]
    have hsum_le : α1 + (1 - α) ≤ 2 := by linarith only [hα1_mem.2, hα.1]
    rw [hid, abs_mul, abs_of_nonneg hsum_nn]
    nlinarith only [hα1_err, hsum_nn, hsum_le, abs_nonneg (α1 - (1 - α))]
  have harg : |α * α + M.flMul α1 α1| ≤ 2 := by
    have hnn : 0 ≤ α * α + M.flMul α1 α1 := by nlinarith only [hα.1, hsq_mem.1]
    rw [abs_of_nonneg hnn]; nlinarith only [hα.1, hα.2, hsq_mem.2]
  have hfma := M.rd_error (α * α + M.flMul α1 α1) (fmt.inRange_of_abs_le_sixteen (by linarith))
  have htri1 := abs_add_le (M.rd (α * α + M.flMul α1 α1) - (α * α + M.flMul α1 α1))
    ((α * α + M.flMul α1 α1) - (α ^ 2 + (1 - α) ^ 2))
  have htri2 := abs_add_le (M.flMul α1 α1 - α1 * α1) (α1 * α1 - (1 - α) ^ 2)
  have heq1 : M.rd (α * α + M.flMul α1 α1) - (α * α + M.flMul α1 α1) +
      ((α * α + M.flMul α1 α1) - (α ^ 2 + (1 - α) ^ 2)) =
      flQAlpha M α α1 - qAlpha α := by dsimp [flQAlpha, RoundingModel.flFma, qAlpha]; ring
  have heq2 : (α * α + M.flMul α1 α1) - (α ^ 2 + (1 - α) ^ 2) =
      (M.flMul α1 α1 - α1 * α1) + (α1 * α1 - (1 - α) ^ 2) := by ring
  rw [heq1] at htri1; rw [heq2] at htri1
  nlinarith only [hfma, harg, hsub, hsq_err, hsq_diff, htri1, htri2, hu]

/-- **Concrete Dual-Regime Sherman-Morrison Gain Error Bound (`O(u)`, uniform in `hi ∈ (0, Ω]`)**:
Covers BOTH the low/medium regime (`hi ≤ Ω / 16`, including subnormal `1 / D` near `hi = Ω / 16`!)
AND the huge-weight regime (`hi > Ω / 16`) for every standard IEEE 754 format (`u ≤ 1 / 32`, i.e.,
BF16, FP16, FP32, FP64). -/
theorem flGains_error {α hi U flU eU : ℝ}
    (hu32 : fmt.unitRoundoff ≤ 1 / 32)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hhi0 : 0 < hi)
    (hU : U ∈ Set.Icc (1 : ℝ) 8)
    (heU : |flU - U| ≤ eU * U) (heUle : eU ≤ 1 / 16) :
    let (flGF, flGB) := flGains M α (M.flSub 1 α) hi flU
    let D := hi * U + qAlpha α
    |flGF - α / D| ≤ 4 * eU + 68 * fmt.unitRoundoff ∧
    |flGB - (1 - α) / D| ≤ 4 * eU + 68 * fmt.unitRoundoff := by
  have hu := fmt.unitRoundoff_pos
  have hsub := fmt.half_minSubnormal_le_quarter_unitRoundoff
  have heU0 : 0 ≤ eU := by
    have : 0 ≤ eU * U := le_trans (abs_nonneg _) heU
    nlinarith only [this, hU.1]
  set u := fmt.unitRoundoff
  set α1 := M.flSub 1 α
  set flQ := flQAlpha M α α1
  set D := hi * U + qAlpha α
  have hα1_mem : α1 ∈ Set.Icc (0 : ℝ) 1 :=
    M.rd_mem_Icc_of_exact M.isExact_zero M.isExact_one (sub_nonneg.mpr hα.2) (by linarith [hα.1])
  have hα1_err : |α1 - (1 - α)| ≤ (5 / 4) * u := M.flSub_error_unit ⟨by norm_num, le_rfl⟩ hα
  have hqlo : (1 : ℝ) / 2 ≤ qAlpha α := half_le_qAlpha α
  have hqhi : qAlpha α ≤ 1 := qAlpha_le_one hα.1 hα.2
  have hqErr : |flQ - qAlpha α| ≤ 6 * u := flQAlpha_error M hα
  have hflQ_lo : 5 / 16 ≤ flQ := by have := (abs_le.mp hqErr).1; linarith only [this, hqlo, hu32]
  have hflQ_hi : flQ ≤ 19 / 16 := by have := (abs_le.mp hqErr).2; linarith only [this, hqhi, hu32]
  have hD_lo : (1 : ℝ) / 2 ≤ D := by dsimp [D]; nlinarith only [hhi0, hU.1, hqlo]
  have hD_pos : 0 < D := by linarith only [hD_lo]
  have hflU_lo : (15 / 16 : ℝ) * U ≤ flU := by
    have := (abs_le.mp heU).1; nlinarith only [this, heUle, hU.1]
  have hflU_hi : flU ≤ (17 / 16 : ℝ) * U := by
    have := (abs_le.mp heU).2; nlinarith only [this, heUle, hU.1]
  unfold flGains
  split_ifs with hLow
  · -- Low/medium regime: hi ≤ Ω / 16 (handles subnormal 1 / D near hi = Ω / 16 via rd_error)
    dsimp [flGainsLow]
    set argD := hi * flU + flQ
    set flD := M.flFma hi flU flQ
    set invD := M.flDiv 1 flD
    have harg_lo : 5 / 16 ≤ argD := by
      dsimp [argD]; nlinarith only [hhi0, hU.1, hflU_lo, hflQ_lo]
    have harg_pos : 0 < argD := by linarith only [harg_lo]
    have harg_hi : argD ≤ fmt.maxFinite := by
      have hmx := fmt.sixteen_le_maxFinite
      dsimp [argD]; nlinarith only [hLow, hhi0, hU.2, hflU_hi, hflQ_hi, hmx]
    have harg_norm : fmt.InNormalRange argD :=
      ⟨by rw [abs_of_pos harg_pos]; linarith only [harg_lo, fmt.minNormal_le_quarter],
       by rw [abs_of_pos harg_pos]; exact harg_hi⟩
    have hflD_err_raw : |flD - argD| ≤ u * argD := by
      have h1 := M.rd_normal_error argD harg_norm
      rw [abs_of_pos harg_pos] at h1
      exact h1
    have harg_diff : |argD - D| ≤ (eU + 12 * u) * D := by
      have hid : argD - D = hi * (flU - U) + (flQ - qAlpha α) := by dsimp [argD, D]; ring
      rw [hid]
      have h1 : |hi * (flU - U)| ≤ eU * (hi * U) := by
        rw [abs_mul, abs_of_pos hhi0]; nlinarith only [heU, hhi0]
      have h2 : |flQ - qAlpha α| ≤ 12 * u * qAlpha α := by nlinarith only [hqErr, hqlo, hu]
      have hhiU_nn : 0 ≤ hi * U := by nlinarith only [hhi0, hU.1]
      exact (abs_add_le _ _).trans (by dsimp [D]; nlinarith only [h1, h2, hhiU_nn, hqlo, heU0, hu])
    have harg_le_2D : argD ≤ 2 * D := by
      have h1 := (abs_le.mp harg_diff).2
      nlinarith only [h1, heUle, hu32, hD_pos]
    have hflD_diff : |flD - D| ≤ (eU + 14 * u) * D := by
      have htri := abs_add_le (flD - argD) (argD - D)
      have heq : (flD - argD) + (argD - D) = flD - D := by ring
      rw [heq] at htri
      nlinarith only [htri, hflD_err_raw, harg_diff, harg_le_2D, hu]
    have hflD_lo : (1 / 2 : ℝ) * D ≤ flD := by
      have h1 := (abs_le.mp hflD_diff).1
      nlinarith only [h1, heUle, hu32, hD_pos]
    have hflD_pos : 0 < flD := by linarith only [hflD_lo, hD_pos]
    have h1flD_le : 1 / flD ≤ 2 * (1 / D) := by
      rw [div_le_iff₀ hflD_pos]; field_simp [ne_of_gt hD_pos]; linarith only [hflD_lo]
    have h1D_le_2 : 1 / D ≤ 2 := by rw [div_le_iff₀ hD_pos]; linarith only [hD_lo]
    have hinv_rng : fmt.InRange (1 / flD) :=
      fmt.inRange_of_abs_le_sixteen
        (by rw [abs_of_pos (by positivity)]; linarith only [h1flD_le, h1D_le_2])
    have hinv_rd : |invD - 1 / flD| ≤ u * (1 / flD) + u / 4 := by
      have h1 := M.rd_error (1 / flD) hinv_rng
      rw [abs_of_pos (by positivity : 0 < 1 / flD)] at h1
      dsimp [invD, RoundingModel.flDiv, u] at hsub ⊢; linarith only [h1, hsub]
    have hrecip : |1 / flD - 1 / D| ≤ (2 * eU + 28 * u) * (1 / D) := by
      have hid : 1 / flD - 1 / D = (D - flD) / (flD * D) := by
        field_simp [ne_of_gt hflD_pos, ne_of_gt hD_pos]
      rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos hflD_pos hD_pos),
        div_le_iff₀ (mul_pos hflD_pos hD_pos)]
      have hmul : (2 * eU + 28 * u) * (1 / D) * (flD * D) = (2 * eU + 28 * u) * flD := by
        field_simp [ne_of_gt hD_pos]
      rw [hmul]; nlinarith only [hflD_diff, hflD_lo, heU0, hu]
    have hinv_diff : |invD - 1 / D| ≤ 4 * eU + (241 / 4) * u := by
      have htri := abs_add_le (invD - 1 / flD) (1 / flD - 1 / D)
      have heq : (invD - 1 / flD) + (1 / flD - 1 / D) = invD - 1 / D := by ring
      rw [heq] at htri
      nlinarith only [htri, hinv_rd, hrecip, h1flD_le, h1D_le_2, heU0, hu]
    have hinv_nonneg : 0 ≤ invD := M.rd_nonneg (by positivity)
    have hinv_le_5 : invD ≤ 5 := by
      have h1 := (abs_le.mp hinv_rd).2
      have hpos : 0 < 1 / flD := by positivity
      nlinarith only [h1, h1flD_le, h1D_le_2, hu32, hu, hpos]
    have hgain : ∀ a flA : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → flA ∈ Set.Icc (0 : ℝ) 1 →
        |flA - a| ≤ (5 / 4) * u → |M.flMul flA invD - a / D| ≤ 4 * eU + 68 * u := by
      intro a flA ha hflA hAerr
      have hprod_le : |flA * invD| ≤ 5 := by
        rw [abs_of_nonneg (mul_nonneg hflA.1 hinv_nonneg)]
        nlinarith only [hflA.1, hflA.2, hinv_nonneg, hinv_le_5]
      have hmul_rd := M.rd_error (flA * invD)
        (fmt.inRange_of_abs_le_sixteen (by linarith only [hprod_le]))
      have hmul_err : |M.flMul flA invD - flA * invD| ≤ (21 / 4) * u := by
        dsimp [RoundingModel.flMul]; nlinarith only [hmul_rd, hprod_le, hsub, hu]
      have hid : flA * invD - a / D = flA * (invD - 1 / D) + (flA - a) * (1 / D) := by ring
      have h1 : |flA * (invD - 1 / D)| ≤ |invD - 1 / D| := by
        rw [abs_mul, abs_of_nonneg hflA.1]
        nlinarith only [hflA.1, hflA.2, abs_nonneg (invD - 1 / D)]
      have h2 : |(flA - a) * (1 / D)| ≤ (5 / 2) * u := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / D)]
        nlinarith only [hAerr, h1D_le_2, abs_nonneg (flA - a)]
      have htri := abs_add_le (M.flMul flA invD - flA * invD) (flA * invD - a / D)
      have heq : M.flMul flA invD - flA * invD + (flA * invD - a / D) =
          M.flMul flA invD - a / D := by ring
      rw [heq] at htri
      have htri2 := abs_add_le (flA * (invD - 1 / D)) ((flA - a) * (1 / D))
      rw [← hid] at htri2
      linarith only [htri, htri2, hmul_err, h1, h2, hinv_diff, hu]
    exact ⟨hgain α α hα hα (by simp [le_of_lt hu]), hgain (1 - α) α1
      ⟨sub_nonneg.mpr hα.2, by linarith only [hα.1]⟩ hα1_mem hα1_err⟩
  · -- High-weight regime: hi > Ω / 16 (avoids hi * U overflow cleanly!)
    push_neg at hLow
    have hmx := fmt.sixteen_le_maxFinite
    have hhi1 : 1 < hi := by linarith only [hLow, hmx]
    dsimp [flGainsHigh]
    set Ds := U + qAlpha α / hi
    set flQhi := M.flDiv flQ hi
    set argDs := flU + flQhi
    set flDs := M.flAdd flU flQhi
    set invDs := M.flDiv 1 flDs
    have hDs_lo : 1 ≤ Ds := by
      dsimp [Ds]; have : 0 ≤ qAlpha α / hi := by positivity
      linarith only [this, hU.1]
    have hDs_pos : 0 < Ds := by linarith only [hDs_lo]
    have hflQhi_le_raw : flQ / hi ≤ 19 / 16 := by
      rw [div_le_iff₀ hhi0]; linarith only [hflQ_hi, hhi1]
    have hflQhi_rng : fmt.InRange (flQ / hi) := by
      rw [FloatFormat.InRange, abs_of_pos (by positivity : 0 < flQ / hi)]
      linarith only [hflQhi_le_raw, hmx]
    have hflQhi_rd : |flQhi - flQ / hi| ≤ (23 / 16) * u := by
      have herr := M.rd_error (flQ / hi) hflQhi_rng
      rw [abs_of_pos (by positivity : 0 < flQ / hi)] at herr
      dsimp [flQhi, RoundingModel.flDiv]; nlinarith only [herr, hflQhi_le_raw, hsub, hu]
    have hflQhi_diff : |flQhi - qAlpha α / hi| ≤ 8 * u := by
      have h1 : |flQ / hi - qAlpha α / hi| ≤ 6 * u := by
        rw [← sub_div, abs_div, abs_of_pos hhi0, div_le_iff₀ hhi0]
        nlinarith only [hqErr, hhi1, hu]
      have htri := abs_add_le (flQhi - flQ / hi) (flQ / hi - qAlpha α / hi)
      have heq : flQhi - flQ / hi + (flQ / hi - qAlpha α / hi) = flQhi - qAlpha α / hi := by ring
      rw [heq] at htri; linarith only [htri, hflQhi_rd, h1, hu]
    have hargDs_diff : |argDs - Ds| ≤ (eU + 8 * u) * Ds := by
      have hid : argDs - Ds = (flU - U) + (flQhi - qAlpha α / hi) := by dsimp [argDs, Ds]; ring
      rw [hid]
      have hUleDs : U ≤ Ds := by
        dsimp [Ds]; have h0 : 0 ≤ qAlpha α / hi := by positivity
        linarith only [h0]
      exact (abs_add_le _ _).trans (by nlinarith only [heU, hflQhi_diff, hUleDs, hDs_lo, heU0, hu])
    have hargDs_lo : (1 / 2 : ℝ) * Ds ≤ argDs := by
      have h1 := (abs_le.mp hargDs_diff).1; nlinarith only [h1, heUle, hu32, hDs_pos]
    have hargDs_pos : 0 < argDs := by linarith only [hargDs_lo, hDs_pos]
    have hargDs_hi : argDs ≤ 11 := by
      have hflQhi_le : flQhi ≤ 2 := by
        have h1 := (abs_le.mp hflQhi_diff).2
        have h2 : qAlpha α / hi ≤ 1 := (div_le_one hhi0).mpr (by linarith only [hqhi, hhi1])
        linarith only [h1, h2, hu32]
      dsimp [argDs]; linarith only [hflU_hi, hU.2, hflQhi_le]
    have hargDs_norm : fmt.InNormalRange argDs :=
      ⟨by rw [abs_of_pos hargDs_pos]; linarith only [hargDs_lo, hDs_lo, fmt.minNormal_le_quarter],
       fmt.inRange_of_abs_le_sixteen (by rw [abs_of_pos hargDs_pos]; linarith only [hargDs_hi])⟩
    have hflDs_rd : |flDs - argDs| ≤ 2 * u * Ds := by
      have h1 := M.rd_normal_error argDs hargDs_norm
      rw [abs_of_pos hargDs_pos] at h1
      have harg_le : argDs ≤ 2 * Ds := by
        have h2 := (abs_le.mp hargDs_diff).2; nlinarith only [h2, heUle, hu32, hDs_pos]
      dsimp [flDs, RoundingModel.flAdd]; nlinarith only [h1, harg_le, hu]
    have hflDs_diff : |flDs - Ds| ≤ (eU + 10 * u) * Ds := by
      have htri := abs_add_le (flDs - argDs) (argDs - Ds)
      have heq : (flDs - argDs) + (argDs - Ds) = flDs - Ds := by ring
      rw [heq] at htri; linarith only [htri, hflDs_rd, hargDs_diff]
    have hflDs_lo : (1 / 2 : ℝ) * Ds ≤ flDs := by
      have h1 := (abs_le.mp hflDs_diff).1; nlinarith only [h1, heUle, hu32, hDs_pos]
    have hflDs_pos : 0 < flDs := by linarith only [hflDs_lo, hDs_pos]
    have h1flDs_le : 1 / flDs ≤ 2 := by
      rw [div_le_iff₀ hflDs_pos]; linarith only [hflDs_lo, hDs_lo]
    have hinvDs_rd : |invDs - 1 / flDs| ≤ (9 / 4) * u := by
      have herr := M.rd_error (1 / flDs)
        (fmt.inRange_of_abs_le_sixteen
          (by rw [abs_of_pos (by positivity : 0 < 1 / flDs)]; linarith only [h1flDs_le]))
      rw [abs_of_pos (by positivity : 0 < 1 / flDs)] at herr
      dsimp [invDs, RoundingModel.flDiv]; nlinarith only [herr, h1flDs_le, hsub, hu]
    have hinvDs_diff : |invDs - 1 / Ds| ≤ 2 * eU + (89 / 4) * u := by
      have hrecip : |1 / flDs - 1 / Ds| ≤ 2 * eU + 20 * u := by
        have hid : 1 / flDs - 1 / Ds = (Ds - flDs) / (flDs * Ds) := by
          field_simp [ne_of_gt hflDs_pos, ne_of_gt hDs_pos]
        rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos hflDs_pos hDs_pos),
          div_le_iff₀ (mul_pos hflDs_pos hDs_pos)]
        have hflDs_ge_half : (1 / 2 : ℝ) ≤ flDs := by linarith only [hflDs_lo, hDs_lo]
        have hmul_lb : (1 / 2 : ℝ) * Ds ≤ flDs * Ds := by nlinarith only [hflDs_ge_half, hDs_pos]
        nlinarith only [hflDs_diff, hmul_lb, heU0, hu]
      have htri := abs_add_le (invDs - 1 / flDs) (1 / flDs - 1 / Ds)
      have heq : invDs - 1 / flDs + (1 / flDs - 1 / Ds) = invDs - 1 / Ds := by ring
      rw [heq] at htri; linarith only [htri, hinvDs_rd, hrecip]
    have hinvDs_nonneg : 0 ≤ invDs := M.rd_nonneg (by positivity)
    have hinvDs_le_3 : invDs ≤ 3 := by
      have h1 := (abs_le.mp hinvDs_rd).2; linarith only [h1, h1flDs_le, hu32]
    have hgain : ∀ a flA : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → flA ∈ Set.Icc (0 : ℝ) 1 →
        |flA - a| ≤ (5 / 4) * u → |M.flMul (M.flDiv flA hi) invDs - a / D| ≤ 4 * eU + 68 * u := by
      intro a flA ha hflA hAerr
      have hbridge : a / D = (a / hi) * (1 / Ds) := by
        dsimp [D, Ds]
        field_simp [ne_of_gt hhi0, ne_of_gt hDs_pos, ne_of_gt hD_pos]
      rw [hbridge]
      set qA := M.flDiv flA hi
      have hqA_mem : qA ∈ Set.Icc (0 : ℝ) 1 :=
        M.rd_mem_Icc_of_exact M.isExact_zero M.isExact_one (div_nonneg hflA.1 (le_of_lt hhi0))
          ((div_le_one hhi0).mpr (by linarith only [hflA.2, hhi1]))
      have hqA_rd : |qA - flA / hi| ≤ (5 / 4) * u := by
        have habs : |flA / hi| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg hflA.1 (le_of_lt hhi0))]
          exact (div_le_one hhi0).mpr (by linarith only [hflA.2, hhi1])
        have herr := M.rd_error (flA / hi)
          (fmt.inRange_of_abs_le_sixteen (by linarith only [habs]))
        dsimp [qA, RoundingModel.flDiv]; nlinarith only [herr, habs, hsub, hu]
      have hqA_diff : |qA - a / hi| ≤ (5 / 2) * u := by
        have h1 : |flA / hi - a / hi| ≤ (5 / 4) * u := by
          rw [← sub_div, abs_div, abs_of_pos hhi0, div_le_iff₀ hhi0]
          nlinarith only [hAerr, hhi1, hu]
        have htri := abs_add_le (qA - flA / hi) (flA / hi - a / hi)
        have heq : qA - flA / hi + (flA / hi - a / hi) = qA - a / hi := by ring
        rw [heq] at htri; linarith only [htri, hqA_rd, h1]
      have hmul_rd : |M.flMul qA invDs - qA * invDs| ≤ (13 / 4) * u := by
        have habs : |qA * invDs| ≤ 3 := by
          rw [abs_of_nonneg (mul_nonneg hqA_mem.1 hinvDs_nonneg)]
          nlinarith only [hqA_mem.1, hqA_mem.2, hinvDs_nonneg, hinvDs_le_3]
        have herr := M.rd_error (qA * invDs)
          (fmt.inRange_of_abs_le_sixteen (by linarith only [habs]))
        dsimp [RoundingModel.flMul]; nlinarith only [herr, habs, hsub, hu]
      have h1 : |qA * (invDs - 1 / Ds)| ≤ |invDs - 1 / Ds| := by
        rw [abs_mul, abs_of_nonneg hqA_mem.1]
        nlinarith only [hqA_mem.1, hqA_mem.2, abs_nonneg (invDs - 1 / Ds)]
      have h2 : |(qA - a / hi) * (1 / Ds)| ≤ (5 / 2) * u := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Ds)]
        have h1Ds : 1 / Ds ≤ 1 := (div_le_one hDs_pos).mpr hDs_lo
        nlinarith only [hqA_diff, h1Ds, abs_nonneg (qA - a / hi)]
      have hid : qA * invDs - (a / hi) * (1 / Ds) =
          qA * (invDs - 1 / Ds) + (qA - a / hi) * (1 / Ds) := by ring
      have htri := abs_add_le (M.flMul qA invDs - qA * invDs) (qA * invDs - (a / hi) * (1 / Ds))
      have heq : M.flMul qA invDs - qA * invDs + (qA * invDs - (a / hi) * (1 / Ds)) =
          M.flMul qA invDs - (a / hi) * (1 / Ds) := by ring
      rw [heq] at htri
      have htri2 := abs_add_le (qA * (invDs - 1 / Ds)) ((qA - a / hi) * (1 / Ds))
      rw [← hid] at htri2
      linarith only [htri, htri2, hmul_rd, h1, h2, hinvDs_diff, heU0, hu]
    exact ⟨hgain α α hα hα (by simp [le_of_lt hu]), hgain (1 - α) α1
      ⟨sub_nonneg.mpr hα.2, by linarith only [hα.1]⟩ hα1_mem hα1_err⟩

/-- **MASTER THEOREM — End-to-End Uniform-in-`ε_r` IEEE 754 Forward Error Bound (`O(u)`)**:
Composes `flLerpTree4_error`, `flFactoredResidual_error`, dual-regime `flGains_error`, and the
final clamped FMA update directly on `flSafeStep` (NO abstract `eMu, eG, eR` placeholders!).

Across every standard IEEE 754 format (BF16, FP16, FP32, FP64) and EVERY weight scale
`hi ∈ (0, Ω]`, the single-step forward error against the exact mathematical closed-form solution
is bounded by `10 * eW + 12 * eU + 220 * u` — **completely independent of `ε_r` and
`κ₂(M) = 1 + q(α)/s`**! -/
theorem flSafeStep_end_to_end_error
    {α img hi U flU w0 w1 w2 w3 v0F v1F v2F v3F v0B v1B v2B v3B eW eU : ℝ}
    {t01 t23 t0123 : SignedWeight}
    (hu32 : fmt.unitRoundoff ≤ 1 / 32)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hI : img ∈ Set.Icc (0 : ℝ) 1)
    (hhi0 : 0 < hi)
    (hU : U ∈ Set.Icc (1 : ℝ) 8)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hw01 : 0 < w0 + w1) (hw23 : 0 < w2 + w3)
    (hv0F : v0F ∈ Set.Icc (0 : ℝ) 1) (hv1F : v1F ∈ Set.Icc (0 : ℝ) 1)
    (hv2F : v2F ∈ Set.Icc (0 : ℝ) 1) (hv3F : v3F ∈ Set.Icc (0 : ℝ) 1)
    (hv0B : v0B ∈ Set.Icc (0 : ℝ) 1) (hv1B : v1B ∈ Set.Icc (0 : ℝ) 1)
    (hv2B : v2B ∈ Set.Icc (0 : ℝ) 1) (hv3B : v3B ∈ Set.Icc (0 : ℝ) 1)
    (he0F : M.IsExact v0F) (he1F : M.IsExact v1F) (he2F : M.IsExact v2F) (he3F : M.IsExact v3F)
    (he0B : M.IsExact v0B) (he1B : M.IsExact v1B) (he2B : M.IsExact v2B) (he3B : M.IsExact v3B)
    (ht01 : 0 ≤ t01.weight ∧ t01.weight ≤ 1 / 2)
    (ht23 : 0 ≤ t23.weight ∧ t23.weight ≤ 1 / 2)
    (ht0123 : 0 ≤ t0123.weight ∧ t0123.weight ≤ 1 / 2)
    (hW01 : |t01.effWeight - w1 / (w0 + w1)| ≤ eW)
    (hW23 : |t23.effWeight - w3 / (w2 + w3)| ≤ eW)
    (hW0123 : |t0123.effWeight - (w2 + w3) / ((w0 + w1) + (w2 + w3))| ≤ eW)
    (heU : |flU - U| ≤ eU * U)
    (heWle : eW ≤ 1 / 32) (heUle : eU ≤ 1 / 16) :
    let α1 := M.flSub 1 α
    let flMuF := flLerpTree4 M v0F v1F v2F v3F t01 t23 t0123
    let flMuB := flLerpTree4 M v0B v1B v2B v3B t01 t23 t0123
    let gains := flGains M α α1 hi flU
    let exactMuF := lerpTree4 w0 w1 w2 w3 v0F v1F v2F v3F
    let exactMuB := lerpTree4 w0 w1 w2 w3 v0B v1B v2B v3B
    let D := hi * U + qAlpha α
    let r := img - compose α exactMuF exactMuB
    let exactOut := clamp01 (mkLocalUnknown (exactMuF + (α / D) * r) (exactMuB + ((1 - α) / D) * r))
    localInfNorm (flSafeStep M α α1 img flMuF flMuB gains.1 gains.2 - exactOut) ≤
      10 * eW + 12 * eU + 220 * fmt.unitRoundoff := by
  intro α1 flMuF flMuB gains exactMuF exactMuB D r exactOut
  have hu := fmt.unitRoundoff_pos
  have hsub := fmt.half_minSubnormal_le_quarter_unitRoundoff
  have heW0 : 0 ≤ eW := le_trans (abs_nonneg _) hW01
  have heU0 : 0 ≤ eU := by
    have : 0 ≤ eU * U := le_trans (abs_nonneg _) heU; nlinarith [hU.1]
  set u := fmt.unitRoundoff
  have hflMuF_mem : flMuF ∈ Set.Icc (0 : ℝ) 1 := by
    have hlo : 0 ≤ min (min v0F v1F) (min v2F v3F) :=
      le_min (le_min hv0F.1 hv1F.1) (le_min hv2F.1 hv3F.1)
    have hhi : max (max v0F v1F) (max v2F v3F) ≤ 1 :=
      max_le (max_le hv0F.2 hv1F.2) (max_le hv2F.2 hv3F.2)
    have hle : min (min v0F v1F) (min v2F v3F) ≤ max (max v0F v1F) (max v2F v3F) :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hch := flLerpTree4_convex_hull M he0F he1F he2F he3F
      (fmt.inRange_of_abs_le_sixteen
        (by rw [abs_le]; constructor <;> linarith only [hlo, hhi, hle]))
      ht01 ht23 ht0123
    exact ⟨le_trans hlo hch.1, le_trans hch.2 hhi⟩
  have hflMuB_mem : flMuB ∈ Set.Icc (0 : ℝ) 1 := by
    have hlo : 0 ≤ min (min v0B v1B) (min v2B v3B) :=
      le_min (le_min hv0B.1 hv1B.1) (le_min hv2B.1 hv3B.1)
    have hhi : max (max v0B v1B) (max v2B v3B) ≤ 1 :=
      max_le (max_le hv0B.2 hv1B.2) (max_le hv2B.2 hv3B.2)
    have hle : min (min v0B v1B) (min v2B v3B) ≤ max (max v0B v1B) (max v2B v3B) :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hch := flLerpTree4_convex_hull M he0B he1B he2B he3B
      (fmt.inRange_of_abs_le_sixteen
        (by rw [abs_le]; constructor <;> linarith only [hlo, hhi, hle]))
      ht01 ht23 ht0123
    exact ⟨le_trans hlo hch.1, le_trans hch.2 hhi⟩
  have hexMu_mem : ∀ v0 v1 v2 v3 : ℝ,
      v0 ∈ Set.Icc (0 : ℝ) 1 → v1 ∈ Set.Icc (0 : ℝ) 1 →
      v2 ∈ Set.Icc (0 : ℝ) 1 → v3 ∈ Set.Icc (0 : ℝ) 1 →
      lerpTree4 w0 w1 w2 w3 v0 v1 v2 v3 ∈ Set.Icc (0 : ℝ) 1 := by
    intro v0 v1 v2 v3 h0 h1 h2 h3
    have htot : 0 < w0 + w1 + w2 + w3 := by linarith only [hw01, hw23]
    rw [lerpTree4_eq_weightedMean (ne_of_gt hw01) (ne_of_gt hw23) (by linarith only [htot])]
    exact ⟨div_nonneg (by nlinarith only [hw0, hw1, hw2, hw3, h0.1, h1.1, h2.1, h3.1])
            (le_of_lt htot),
           (div_le_one htot).mpr
            (by nlinarith only [hw0, hw1, hw2, hw3, h0.2, h1.2, h2.2, h3.2])⟩
  have hexF_mem : exactMuF ∈ Set.Icc (0 : ℝ) 1 := hexMu_mem _ _ _ _ hv0F hv1F hv2F hv3F
  have hexB_mem : exactMuB ∈ Set.Icc (0 : ℝ) 1 := hexMu_mem _ _ _ _ hv0B hv1B hv2B hv3B
  have hErrMuF : |flMuF - exactMuF| ≤ (9 / 2) * u + 2 * eW :=
    flLerpTree4_error M hw0 hw1 hw2 hw3 hw01 hw23 hv0F hv1F hv2F hv3F he0F he1F he2F he3F
      ht01 ht23 ht0123 hW01 hW23 hW0123
  have hErrMuB : |flMuB - exactMuB| ≤ (9 / 2) * u + 2 * eW :=
    flLerpTree4_error M hw0 hw1 hw2 hw3 hw01 hw23 hv0B hv1B hv2B hv3B he0B he1B he2B he3B
      ht01 ht23 ht0123 hW01 hW23 hW0123
  set flR := flFactoredResidual M α α1 img flMuF flMuB
  have hErrR : |flR - r| ≤ 2 * eW + (47 / 4) * u := by
    have h1 := flFactoredResidual_error M hα hI hflMuF_mem hflMuB_mem hErrMuF hErrMuB
    linarith only [h1]
  have hErrG := flGains_error M hu32 hα hhi0 hU heU heUle
  have hr_abs : |r| ≤ 1 := by
    have hc0 : 0 ≤ compose α exactMuF exactMuB := by
      dsimp [compose]; nlinarith only [hα.1, hα.2, hexF_mem.1, hexB_mem.1]
    have hc1 : compose α exactMuF exactMuB ≤ 1 := by
      dsimp [compose]; nlinarith only [hα.1, hα.2, hexF_mem.2, hexB_mem.2]
    dsimp [r]; rw [abs_le]; constructor <;> linarith only [hI.1, hI.2, hc0, hc1]
  have hDlo : (1 : ℝ) / 2 ≤ D := by
    dsimp [D]; nlinarith only [half_le_qAlpha α, hhi0, hU.1]
  have hDpos : 0 < D := by linarith only [hDlo]
  have hgF_mem : α / D ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨div_nonneg hα.1 (le_of_lt hDpos), (div_le_iff₀ hDpos).mpr (by linarith only [hα.2, hDlo])⟩
  have hgB_mem : (1 - α) / D ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨div_nonneg (sub_nonneg.mpr hα.2) (le_of_lt hDpos),
     (div_le_iff₀ hDpos).mpr (by linarith only [hα.1, hDlo])⟩
  set eMu := (9 / 2) * u + 2 * eW
  set eR := 2 * eW + (47 / 4) * u
  set eG := 4 * eU + 68 * u
  have hcomp : ∀ (mu flMu g flG : ℝ),
      mu ∈ Set.Icc (0 : ℝ) 1 → g ∈ Set.Icc (0 : ℝ) 2 →
      |flMu - mu| ≤ eMu → |flG - g| ≤ eG →
      |clamp01Scalar (M.flFma flG flR flMu) - clamp01Scalar (mu + g * r)| ≤
        10 * eW + 12 * eU + 220 * u := by
    intro mu flMu g flG hmu hg hEM hEG
    refine (abs_clamp01Scalar_sub_le _ _).trans ?_
    have heG0 : 0 ≤ eG := by dsimp [eG]; linarith only [heU0, hu]
    have hdiff : |flG * flR + flMu - (mu + g * r)| ≤ eMu + eG + 2 * eR + eG * eR := by
      have hid : flG * flR + flMu - (mu + g * r) =
          (flMu - mu) + (flG - g) * r + g * (flR - r) + (flG - g) * (flR - r) := by ring
      rw [hid]
      have h1 : |(flG - g) * r| ≤ eG := by
        rw [abs_mul]; nlinarith only [hEG, hr_abs, abs_nonneg (flG - g), abs_nonneg r]
      have h2 : |g * (flR - r)| ≤ 2 * eR := by
        rw [abs_mul, abs_of_nonneg hg.1]
        nlinarith only [hg.1, hg.2, hErrR, abs_nonneg (flR - r)]
      have h3 : |(flG - g) * (flR - r)| ≤ eG * eR := by
        rw [abs_mul]; exact mul_le_mul hEG hErrR (abs_nonneg _) heG0
      have t1 := abs_add_le ((flMu - mu) + (flG - g) * r + g * (flR - r)) ((flG - g) * (flR - r))
      have t2 := abs_add_le ((flMu - mu) + (flG - g) * r) (g * (flR - r))
      have t3 := abs_add_le (flMu - mu) ((flG - g) * r)
      linarith only [t1, t2, t3, hEM, h1, h2, h3]
    have heR_le : eR ≤ 1 / 2 := by dsimp [eR]; linarith only [heWle, hu32]
    have heG_le : eG ≤ 3 := by dsimp [eG]; linarith only [heUle, hu32]
    have heMu_le : eMu ≤ 1 / 4 := by dsimp [eMu]; linarith only [heWle, hu32]
    have hprod_le : eG * eR ≤ (1 / 2) * eG := by nlinarith only [heG0, heR_le]
    have hexact_abs : |mu + g * r| ≤ 3 := by
      have hgr : |g * r| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg hg.1]; nlinarith only [hg.1, hg.2, hr_abs, abs_nonneg r]
      have hmua : |mu| ≤ 1 := by rw [abs_of_nonneg hmu.1]; exact hmu.2
      exact (abs_add_le _ _).trans (by linarith only [hgr, hmua])
    have hfl_abs : |flG * flR + flMu| ≤ 10 := by
      have htri : |flG * flR + flMu| ≤ |flG * flR + flMu - (mu + g * r)| + |mu + g * r| := by
        simpa using abs_add_le (flG * flR + flMu - (mu + g * r)) (mu + g * r)
      linarith only [htri, hdiff, hprod_le, heMu_le, heR_le, heG_le, hexact_abs]
    have hrd := M.rd_error (flG * flR + flMu)
      (fmt.inRange_of_abs_le_sixteen (by linarith only [hfl_abs]))
    have hrd' : |M.rd (flG * flR + flMu) - (flG * flR + flMu)| ≤ 10 * u + u / 4 := by
      dsimp [u] at hsub ⊢
      nlinarith only [hrd, hfl_abs, hsub, hu]
    have htri := abs_add_le (M.rd (flG * flR + flMu) - (flG * flR + flMu))
      (flG * flR + flMu - (mu + g * r))
    have heq : M.rd (flG * flR + flMu) - (flG * flR + flMu) + (flG * flR + flMu - (mu + g * r)) =
        M.flFma flG flR flMu - (mu + g * r) := by dsimp [RoundingModel.flFma]; ring
    rw [heq] at htri
    dsimp [eMu, eR, eG] at hdiff hprod_le
    linarith only [htri, hrd', hdiff, hprod_le, heW0, heU0, hu]
  simp only [localInfNorm, foreground, background, Pi.sub_apply, flSafeStep, exactOut, clamp01,
    mkLocalUnknown, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact max_le (hcomp exactMuF flMuF (α / D) gains.1 hexF_mem hgF_mem hErrMuF hErrG.1)
               (hcomp exactMuB flMuB ((1 - α) / D) gains.2 hexB_mem hgB_mem hErrMuB hErrG.2)

/-! ### 5. Multi-Iteration & Heterogeneous-Resolution Pyramid IEEE 754 Accuracy -/

/-- **Single-Level Multi-Iteration IEEE 754 Grid Accuracy**:
If a floating-point grid step `flStep` tracks `data.clampedGridStep` within `δ` per step
(guaranteed `δ = O(u)` uniformly in `ε_r` by `flSafeStep_end_to_end_error`), then after `k`
iterations on an `h × w` grid, `gridSupDist (flStep^[k] s_fl) (exactStep^[k] s_ex)` grows at
most as `(5/4)^k · gridSupDist s_fl s_ex + ∑_{j<k} (5/4)^j · δ`! -/
theorem grid_multi_iter_ieee754_error {h w : ℕ} [NeZero h] [NeZero w]
    {data : GridData h w} (ha : GridAssumptions data)
    (flStep : GridState h w → GridState h w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfl : ∀ s, gridSupDist (flStep s) (data.clampedGridStep s) ≤ δ)
    (sFl sEx : GridState h w) (k : ℕ) :
    gridSupDist (flStep^[k] sFl) (data.clampedGridStep^[k] sEx) ≤
      (5 / 4 : ℝ) ^ k * gridSupDist sFl sEx +
        defectSeries (List.replicate k ⟨5 / 4, δ, by norm_num, hδ⟩) := by
  let b : LevelBound := ⟨5 / 4, δ, by norm_num, hδ⟩
  let steps : List (LevelBound × (GridState h w → GridState h w) ×
      (GridState h w → GridState h w)) :=
    List.replicate k (b, flStep, data.clampedGridStep)
  have hsim := multilevel_pair_simulation (gridSupDist (h := h) (w := w))
    gridSupDist_triangle steps sFl sEx (by
      intro p hp x y
      have hEq : p = (b, flStep, data.clampedGridStep) := List.eq_of_mem_replicate hp
      subst hEq
      exact ⟨gridSupDist_clampedGridStep_le ha x y, hfl x⟩)
  have hmap : steps.map Prod.fst = List.replicate k b := by
    simp [steps]
  have hgp : ∀ n : ℕ, gainProduct (List.replicate n b) = (5 / 4 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp [gainProduct]
    | succ n ih => simp [List.replicate_succ, gainProduct, b, ih, pow_succ']
  have h1 : ∀ (n : ℕ) (s : GridState h w),
      (List.replicate n (b, flStep, data.clampedGridStep)).foldl (fun x p => p.2.1 x) s =
        flStep^[n] s := by
    intro n s; induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.foldl_cons, Function.iterate_succ_apply]; exact ih _
  have h2 : ∀ (n : ℕ) (s : GridState h w),
      (List.replicate n (b, flStep, data.clampedGridStep)).foldl (fun y p => p.2.2 y) s =
        data.clampedGridStep^[n] s := by
    intro n s; induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.foldl_cons, Function.iterate_succ_apply]; exact ih _
  have h1k : steps.foldl (fun x p => p.2.1 x) sFl = flStep^[k] sFl := h1 k sFl
  have h2k : steps.foldl (fun y p => p.2.2 y) sEx = data.clampedGridStep^[k] sEx := h2 k sEx
  rw [h1k, h2k, hmap, hgp] at hsim
  exact hsim

/-- **Heterogeneous-Resolution Pyramid Transfer + Level Solve Composition**:
Resizing from coarse level `(h₁, w₁)` to fine level `(h₂, w₂)` is non-expansive (`gain = 1`), so
running `k` fine-level IEEE 754 iterations after nearest-neighbor upsampling yields an exact
end-to-end coarse-to-fine error recurrence independent of `ε_r`! -/
theorem pyramid_transfer_and_solve_ieee754_error
    {h₁ w₁ h₂ w₂ : ℕ} [NeZero h₁] [NeZero w₁] [NeZero h₂] [NeZero w₂]
    {data₂ : GridData h₂ w₂} (ha₂ : GridAssumptions data₂)
    (flStep₂ : GridState h₂ w₂ → GridState h₂ w₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfl₂ : ∀ s, gridSupDist (flStep₂ s) (data₂.clampedGridStep s) ≤ δ)
    (sFl₁ sEx₁ : GridState h₁ w₁) (k : ℕ) :
    let upFl := resizeGridState (h₂ := h₂) (w₂ := w₂) (NeZero.pos h₁) (NeZero.pos w₁) sFl₁
    let upEx := resizeGridState (h₂ := h₂) (w₂ := w₂) (NeZero.pos h₁) (NeZero.pos w₁) sEx₁
    gridSupDist (flStep₂^[k] upFl) (data₂.clampedGridStep^[k] upEx) ≤
      (5 / 4 : ℝ) ^ k * gridSupDist sFl₁ sEx₁ +
        defectSeries (List.replicate k ⟨5 / 4, δ, by norm_num, hδ⟩) := by
  intro upFl upEx
  have hiter := grid_multi_iter_ieee754_error ha₂ flStep₂ hδ hfl₂ upFl upEx k
  have hres := gridSupDist_resize_le (h₂ := h₂) (w₂ := w₂) sFl₁ sEx₁
  have hpow : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ k := by positivity
  exact hiter.trans (by nlinarith)

end FlSolver

end FastMLFE2.IEEE754
