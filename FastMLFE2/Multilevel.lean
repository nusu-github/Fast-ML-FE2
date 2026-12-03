import FastMLFE2.Grid

namespace FastMLFE2

/-!
# Multilevel Coarse-to-Fine Pyramid and Unified Affine Error Propagation

Provides:
- Nearest-neighbor grid resizing (`resizeGridState`) with same-size identity and exact
  sup-norm nonexpansiveness (`gridSupDist_resize_le`).
- **One unified affine-recurrence theorem** (`affineFold_eq`, `multilevel_error_bound`,
  `multilevel_pair_simulation`) subsuming multilevel convergence, additive-defect stability,
  exact-vs-proxy comparison, and heterogeneous-resolution exact-vs-IEEE754 pyramid simulation.
- Uniform-in-`ε_r` **`5/4`-Lipschitz stability** of `clampedGridStep` on 2D grids.
- Concise `1 × 1` clamped multilevel fixed-point non-uniqueness lift.
-/

/-! ### Nearest-Neighbor Resize and Grid Sup-Norm -/

/-- Nearest-neighbor 1D coordinate map `min(src - 1, (i * src) / dst)`. -/
def nnIndex (src dst : ℕ) (hsrc : 0 < src) (i : Fin dst) : Fin src :=
  ⟨min (src - 1) ((i.val * src) / dst), by omega⟩

theorem nnIndex_self (n : ℕ) (hn : 0 < n) (i : Fin n) : nnIndex n n hn i = i := by
  ext
  simp only [nnIndex]
  rw [Nat.mul_div_cancel _ hn]
  omega

/-- 2D nearest-neighbor resize of a `GridState`. -/
def resizeGridState {h₁ w₁ h₂ w₂ : ℕ} (hh₁ : 0 < h₁) (hw₁ : 0 < w₁)
    (s : GridState h₁ w₁) : GridState h₂ w₂ :=
  fun p => s (nnIndex h₁ h₂ hh₁ p.1, nnIndex w₁ w₂ hw₁ p.2)

theorem resizeGridState_self {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (s : GridState h w) :
    resizeGridState hh hw s = s := by
  funext p
  simp [resizeGridState, nnIndex_self]

theorem resizeGridState_boxed {h₁ w₁ h₂ w₂ : ℕ} (hh₁ : 0 < h₁) (hw₁ : 0 < w₁)
    {s : GridState h₁ w₁} (hb : GridData.IsBoxedState s) :
    GridData.IsBoxedState (resizeGridState (h₂ := h₂) (w₂ := w₂) hh₁ hw₁ s) :=
  fun p => hb (nnIndex h₁ h₂ hh₁ p.1, nnIndex w₁ w₂ hw₁ p.2)

/-- Grid infinity-norm distance `max_p ‖s₁ p - s₂ p‖_∞` on a nonempty `h × w` grid. -/
noncomputable def gridSupDist {h w : ℕ} [NeZero h] [NeZero w]
    (s₁ s₂ : GridState h w) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Pixel h w => localInfNorm (s₁ p - s₂ p))

theorem localInfNorm_le_gridSupDist {h w : ℕ} [NeZero h] [NeZero w]
    (s₁ s₂ : GridState h w) (p : Pixel h w) :
    localInfNorm (s₁ p - s₂ p) ≤ gridSupDist s₁ s₂ :=
  Finset.le_sup' (fun q : Pixel h w => localInfNorm (s₁ q - s₂ q)) (Finset.mem_univ p)

theorem gridSupDist_nonneg {h w : ℕ} [NeZero h] [NeZero w] (s₁ s₂ : GridState h w) :
    0 ≤ gridSupDist s₁ s₂ := by
  have p : Pixel h w := (⟨0, NeZero.pos h⟩, ⟨0, NeZero.pos w⟩)
  exact le_trans (localInfNorm_nonneg _) (localInfNorm_le_gridSupDist s₁ s₂ p)

theorem gridSupDist_self {h w : ℕ} [NeZero h] [NeZero w] (s : GridState h w) :
    gridSupDist s s = 0 := by
  apply le_antisymm _ (gridSupDist_nonneg s s)
  simp [gridSupDist, localInfNorm, foreground, background]

theorem gridSupDist_le_iff {h w : ℕ} [NeZero h] [NeZero w] {s₁ s₂ : GridState h w} {B : ℝ} :
    gridSupDist s₁ s₂ ≤ B ↔ ∀ p : Pixel h w, localInfNorm (s₁ p - s₂ p) ≤ B := by
  simp [gridSupDist]

theorem gridSupDist_triangle {h w : ℕ} [NeZero h] [NeZero w] (s₁ s₂ s₃ : GridState h w) :
    gridSupDist s₁ s₃ ≤ gridSupDist s₁ s₂ + gridSupDist s₂ s₃ := by
  rw [gridSupDist_le_iff]
  intro p
  have h1 := localInfNorm_le_gridSupDist s₁ s₂ p
  have h2 := localInfNorm_le_gridSupDist s₂ s₃ p
  simp only [localInfNorm, foreground, background, Pi.sub_apply] at h1 h2 ⊢
  have hf : |s₁ p 0 - s₃ p 0| ≤ |s₁ p 0 - s₂ p 0| + |s₂ p 0 - s₃ p 0| := abs_sub_le _ _ _
  have hb : |s₁ p 1 - s₃ p 1| ≤ |s₁ p 1 - s₂ p 1| + |s₂ p 1 - s₃ p 1| := abs_sub_le _ _ _
  exact max_le (by linarith [le_max_left |s₁ p 0 - s₂ p 0| |s₁ p 1 - s₂ p 1|,
                             le_max_left |s₂ p 0 - s₃ p 0| |s₂ p 1 - s₃ p 1|])
               (by linarith [le_max_right |s₁ p 0 - s₂ p 0| |s₁ p 1 - s₂ p 1|,
                             le_max_right |s₂ p 0 - s₃ p 0| |s₂ p 1 - s₃ p 1|])

/-- Nearest-neighbor resize is non-expansive for the grid sup-norm distance. -/
theorem gridSupDist_resize_le {h₁ w₁ h₂ w₂ : ℕ}
    [NeZero h₁] [NeZero w₁] [NeZero h₂] [NeZero w₂]
    (s₁ s₂ : GridState h₁ w₁) :
    gridSupDist (h := h₂) (w := w₂)
        (resizeGridState (NeZero.pos h₁) (NeZero.pos w₁) s₁)
        (resizeGridState (NeZero.pos h₁) (NeZero.pos w₁) s₂) ≤
      gridSupDist s₁ s₂ := by
  rw [gridSupDist_le_iff]
  intro p
  exact localInfNorm_le_gridSupDist s₁ s₂
    (nnIndex h₁ h₂ (NeZero.pos h₁) p.1, nnIndex w₁ w₂ (NeZero.pos w₁) p.2)

/-- **Uniform-in-`ε_r` `5/4`-Lipschitz Stability of `clampedGridStep`**:
For every `GridData` satisfying `GridAssumptions`, one simultaneous clamped grid step satisfies
`gridSupDist (clampedGridStep s₁) (clampedGridStep s₂) ≤ (5 / 4) * gridSupDist s₁ s₂`,
completely independent of `ε_r > 0` and `ω ≥ 0`! -/
theorem gridSupDist_clampedGridStep_le {h w : ℕ} [NeZero h] [NeZero w]
    {data : GridData h w} (ha : GridAssumptions data) (s₁ s₂ : GridState h w) :
    gridSupDist (data.clampedGridStep s₁) (data.clampedGridStep s₂) ≤
      (5 / 4 : ℝ) * gridSupDist s₁ s₂ := by
  rw [gridSupDist_le_iff]
  intro p
  refine (clamp01_nonexpansive _ _).trans ?_
  set c₁ := data.localCtx s₁ p
  set c₂ := data.localCtx s₂ p
  haveI : CoreMathAssumptions c₁ := data.coreAssumptions ha s₁ p
  haveI : CoreMathAssumptions c₂ := data.coreAssumptions ha s₂ p
  have hsw : SameWeightData c₁ c₂ := data.localCtx_sameWeightData_iter s₁ s₂ p
  have hW : c₁.effWeight = c₂.effWeight := hsw.effWeight_eq
  have hD : c₁.weightedMeanDenom = c₂.weightedMeanDenom := hsw.weightedMeanDenom_eq
  have hα : c₁.alphaCenter = c₂.alphaCenter := rfl
  have hI : c₁.imageValue = c₂.imageValue := rfl
  have hαMem : c₁.alphaCenter ∈ Set.Icc (0 : ℝ) 1 := ha.alphaMem p
  have hDlo : (1 : ℝ) / 2 ≤ c₁.weightedMeanDenom := c₁.half_le_weightedMeanDenom
  have hDpos : 0 < c₁.weightedMeanDenom := c₁.weightedMeanDenom_pos
  have hWpos : 0 < c₁.effWeight := c₁.effWeight_pos
  set Δ := gridSupDist s₁ s₂
  have hΔ : 0 ≤ Δ := gridSupDist_nonneg s₁ s₂
  have hmean_diff : ∀ (sel : LocalUnknown → ℝ) (prior : ℝ),
      (∀ q, |sel (s₁ q) - sel (s₂ q)| ≤ Δ) →
      |(∑ d : Direction4, c₁.neighborWeight d * sel (s₁ (clampedNeighbor p d)) +
          c₁.anchorWeight * prior) / c₁.effWeight -
       (∑ d : Direction4, c₁.neighborWeight d * sel (s₂ (clampedNeighbor p d)) +
          c₁.anchorWeight * prior) / c₁.effWeight| ≤ Δ := by
    intro sel prior hsel
    rw [← sub_div, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
    have hsub :
        (∑ d : Direction4, c₁.neighborWeight d * sel (s₁ (clampedNeighbor p d)) +
          c₁.anchorWeight * prior) -
        (∑ d : Direction4, c₁.neighborWeight d * sel (s₂ (clampedNeighbor p d)) +
          c₁.anchorWeight * prior) =
        ∑ d : Direction4,
          c₁.neighborWeight d *
            (sel (s₁ (clampedNeighbor p d)) - sel (s₂ (clampedNeighbor p d))) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsub]
    calc |∑ d : Direction4,
            c₁.neighborWeight d *
              (sel (s₁ (clampedNeighbor p d)) - sel (s₂ (clampedNeighbor p d)))|
        ≤ ∑ d : Direction4,
            |c₁.neighborWeight d *
              (sel (s₁ (clampedNeighbor p d)) - sel (s₂ (clampedNeighbor p d)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d : Direction4,
            c₁.neighborWeight d *
              |sel (s₁ (clampedNeighbor p d)) - sel (s₂ (clampedNeighbor p d))| := by
          refine Finset.sum_congr rfl fun d _ => by
            rw [abs_mul, abs_of_pos (c₁.neighborWeight_pos d)]
      _ ≤ ∑ d : Direction4, c₁.neighborWeight d * Δ :=
          Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (hsel _) (le_of_lt (c₁.neighborWeight_pos d))
      _ = c₁.totalWeight * Δ := by rw [← Finset.sum_mul]; rfl
      _ ≤ Δ * c₁.effWeight := by
          have hanc : 0 ≤ c₁.anchorWeight := ha.anchorNonneg
          dsimp [LocalContext.effWeight]; nlinarith
  have hFgMean : |c₁.effForegroundMean - c₂.effForegroundMean| ≤ Δ := by
    have hnw : ∀ d, c₂.neighborWeight d = c₁.neighborWeight d :=
      fun d => (hsw.neighborWeight_eq d).symm
    have h1 := hmean_diff foreground (data.fgPrior p) fun q =>
      le_trans (le_max_left _ _) (localInfNorm_le_gridSupDist s₁ s₂ q)
    simpa [LocalContext.effForegroundMean, LocalContext.effForegroundSum,
      LocalContext.foregroundSum, c₁, c₂, GridData.localCtx, hW, hnw] using h1
  have hBgMean : |c₁.effBackgroundMean - c₂.effBackgroundMean| ≤ Δ := by
    have hnw : ∀ d, c₂.neighborWeight d = c₁.neighborWeight d :=
      fun d => (hsw.neighborWeight_eq d).symm
    have h1 := hmean_diff background (data.bgPrior p) fun q =>
      le_trans (le_max_right _ _) (localInfNorm_le_gridSupDist s₁ s₂ q)
    simpa [LocalContext.effBackgroundMean, LocalContext.effBackgroundSum,
      LocalContext.backgroundSum, c₁, c₂, GridData.localCtx, hW, hnw] using h1
  have hstep : ∀ (a dF dB : ℝ), a ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ 1 - a ^ 2 / c₁.weightedMeanDenom →
      |dF| ≤ Δ → |dB| ≤ Δ →
      |(1 - a ^ 2 / c₁.weightedMeanDenom) * dF - (a * (1 - a) / c₁.weightedMeanDenom) * dB| ≤
        (5 / 4) * Δ := by
    intro a dF dB haM hnn hdF hdB
    have hcross : 0 ≤ a * (1 - a) / c₁.weightedMeanDenom :=
      div_nonneg (mul_nonneg haM.1 (sub_nonneg.mpr haM.2)) (le_of_lt hDpos)
    have hnum : a * (1 - 2 * a) ≤ 1 / 8 := by nlinarith [sq_nonneg (4 * a - 1)]
    have hsum :
        (1 - a ^ 2 / c₁.weightedMeanDenom) + a * (1 - a) / c₁.weightedMeanDenom ≤ 5 / 4 := by
      have hdiv : a * (1 - 2 * a) / c₁.weightedMeanDenom ≤ 1 / 4 := by
        rw [div_le_iff₀ hDpos]; linarith
      linarith [show (1 - a ^ 2 / c₁.weightedMeanDenom) + a * (1 - a) / c₁.weightedMeanDenom =
        1 + a * (1 - 2 * a) / c₁.weightedMeanDenom by ring]
    calc |(1 - a ^ 2 / c₁.weightedMeanDenom) * dF - (a * (1 - a) / c₁.weightedMeanDenom) * dB|
        ≤ |(1 - a ^ 2 / c₁.weightedMeanDenom) * dF| + |(a * (1 - a) / c₁.weightedMeanDenom) * dB| :=
          abs_sub _ _
      _ = (1 - a ^ 2 / c₁.weightedMeanDenom) * |dF| +
            (a * (1 - a) / c₁.weightedMeanDenom) * |dB| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hcross]
      _ ≤ (1 - a ^ 2 / c₁.weightedMeanDenom) * Δ + (a * (1 - a) / c₁.weightedMeanDenom) * Δ :=
          add_le_add (mul_le_mul_of_nonneg_left hdF hnn) (mul_le_mul_of_nonneg_left hdB hcross)
      _ ≤ (5 / 4) * Δ := by nlinarith
  have hnnF : 0 ≤ 1 - c₁.alphaCenter ^ 2 / c₁.weightedMeanDenom := by
    rw [sub_nonneg, div_le_one hDpos]
    dsimp [LocalContext.weightedMeanDenom, qAlpha]; linarith [sq_nonneg (1 - c₁.alphaCenter)]
  have hnnB : 0 ≤ 1 - (1 - c₁.alphaCenter) ^ 2 / c₁.weightedMeanDenom := by
    rw [sub_nonneg, div_le_one hDpos]
    dsimp [LocalContext.weightedMeanDenom, qAlpha]; linarith [sq_nonneg c₁.alphaCenter]
  simp only [localInfNorm, foreground, background, Pi.sub_apply]
  change max |foreground c₁.closedFormSolution - foreground c₂.closedFormSolution|
             |background c₁.closedFormSolution - background c₂.closedFormSolution| ≤ (5 / 4) * Δ
  rw [c₁.closedFormSolution_fg, c₂.closedFormSolution_fg,
      c₁.closedFormSolution_bg, c₂.closedFormSolution_bg]
  refine max_le ?_ ?_
  · have hid :
        (c₁.effForegroundMean + c₁.alphaCenter * c₁.meanResidual / c₁.weightedMeanDenom) -
        (c₂.effForegroundMean + c₂.alphaCenter * c₂.meanResidual / c₂.weightedMeanDenom) =
        (1 - c₁.alphaCenter ^ 2 / c₁.weightedMeanDenom) *
          (c₁.effForegroundMean - c₂.effForegroundMean) -
        (c₁.alphaCenter * (1 - c₁.alphaCenter) / c₁.weightedMeanDenom) *
          (c₁.effBackgroundMean - c₂.effBackgroundMean) := by
      simp only [LocalContext.meanResidual, compose, ← hD, ← hα, ← hI]; ring
    rw [hid]
    exact hstep c₁.alphaCenter _ _ hαMem hnnF hFgMean hBgMean
  · have hid :
        (c₁.effBackgroundMean + (1 - c₁.alphaCenter) * c₁.meanResidual / c₁.weightedMeanDenom) -
        (c₂.effBackgroundMean + (1 - c₂.alphaCenter) * c₂.meanResidual / c₂.weightedMeanDenom) =
        (1 - (1 - c₁.alphaCenter) ^ 2 / c₁.weightedMeanDenom) *
          (c₁.effBackgroundMean - c₂.effBackgroundMean) -
        ((1 - c₁.alphaCenter) * (1 - (1 - c₁.alphaCenter)) / c₁.weightedMeanDenom) *
          (c₁.effForegroundMean - c₂.effForegroundMean) := by
      simp only [LocalContext.meanResidual, compose, ← hD, ← hα, ← hI]; ring
    rw [hid]
    exact hstep (1 - c₁.alphaCenter) _ _
      ⟨sub_nonneg.mpr hαMem.2, by linarith [hαMem.1]⟩ hnnB hBgMean hFgMean

/-! ### Unified Affine-Recurrence Multilevel Error Propagation -/

/-- Per-level amplification factor `gain ≥ 0` and additive defect `defect ≥ 0`
(capturing transfer gap, near-binary proxy defect, or IEEE 754 rounding error). -/
structure LevelBound where
  gain : ℝ
  defect : ℝ
  gainNonneg : 0 ≤ gain
  defectNonneg : 0 ≤ defect

/-- Product of per-level amplification gains `∏_k L_k`. -/
def gainProduct : List LevelBound → ℝ
  | [] => 1
  | b :: bs => b.gain * gainProduct bs

/-- Weighted accumulation of per-level additive defects `∑_k (∏_{m > k} L_m) δ_k`. -/
def defectSeries : List LevelBound → ℝ
  | [] => 0
  | b :: bs => gainProduct bs * b.defect + defectSeries bs

theorem gainProduct_nonneg : ∀ bs : List LevelBound, 0 ≤ gainProduct bs
  | [] => by simp [gainProduct]
  | b :: bs => mul_nonneg b.gainNonneg (gainProduct_nonneg bs)

theorem defectSeries_nonneg : ∀ bs : List LevelBound, 0 ≤ defectSeries bs
  | [] => by simp [defectSeries]
  | b :: bs => add_nonneg (mul_nonneg (gainProduct_nonneg bs) b.defectNonneg)
      (defectSeries_nonneg bs)

/-- Apply a list of affine error recurrences `e ↦ L_k · e + δ_k` from coarse to fine. -/
def affineFold : List LevelBound → ℝ → ℝ
  | [], e => e
  | b :: bs, e => affineFold bs (b.gain * e + b.defect)

/-- **Closed-Form Affine Recurrence Identity**: folding `e ↦ L_k e + δ_k` over any pyramid schedule
equals `gainProduct bs * e₀ + defectSeries bs`. -/
theorem affineFold_eq (bs : List LevelBound) (e₀ : ℝ) :
    affineFold bs e₀ = gainProduct bs * e₀ + defectSeries bs := by
  induction bs generalizing e₀ with
  | nil => simp [affineFold, gainProduct, defectSeries]
  | cons b bs ih =>
    simp only [affineFold, gainProduct, defectSeries]
    rw [ih]
    ring

theorem affineFold_mono (bs : List LevelBound) {e₁ e₂ : ℝ} (h : e₁ ≤ e₂) :
    affineFold bs e₁ ≤ affineFold bs e₂ := by
  rw [affineFold_eq, affineFold_eq]
  have := mul_le_mul_of_nonneg_left h (gainProduct_nonneg bs)
  linarith

/-- **Unified Multilevel Stability / Simulation / Convergence Theorem**:
Given any sequence of per-level abstract states (or exact-vs-approximate state pairs) with initial
error `e₀`, if each coarse-to-fine level `b` satisfies `err_after ≤ b.gain * err_before + b.defect`,
then the final fine-level error satisfies `err_final ≤ gainProduct bs * e₀ + defectSeries bs`. -/
theorem multilevel_error_bound {α : Type*} (err : α → ℝ) :
    ∀ (steps : List (LevelBound × (α → α))) (x₀ : α),
      (∀ p ∈ steps, ∀ x, err (p.2 x) ≤ p.1.gain * err x + p.1.defect) →
      err (steps.foldl (fun x p => p.2 x) x₀) ≤
        gainProduct (steps.map Prod.fst) * err x₀ + defectSeries (steps.map Prod.fst)
  | [], x₀, _ => by simp [gainProduct, defectSeries]
  | (b, f) :: rest, x₀, hstep => by
    simp only [List.foldl_cons, List.map_cons]
    have hrest := multilevel_error_bound err rest (f x₀) (fun p hp => hstep p (by simp [hp]))
    have hfirst := hstep (b, f) (by simp) x₀
    have hmono := affineFold_mono (rest.map Prod.fst) hfirst
    rw [affineFold_eq, affineFold_eq] at hmono
    calc err (rest.foldl (fun x p => p.2 x) (f x₀))
        ≤ gainProduct (rest.map Prod.fst) * err (f x₀) + defectSeries (rest.map Prod.fst) := hrest
      _ ≤ gainProduct (rest.map Prod.fst) * (b.gain * err x₀ + b.defect) +
            defectSeries (rest.map Prod.fst) := hmono
      _ = gainProduct (b :: rest.map Prod.fst) * err x₀ +
            defectSeries (b :: rest.map Prod.fst) := by
          simp only [gainProduct, defectSeries]; ring

/-- **Exact-vs-Approximate (Proxy or IEEE 754 Float) Pairwise Multilevel Simulation**:
If `exactStep` is `L`-Lipschitz and `approxStep` has additive defect `≤ δ` against `exactStep`
at every level, then the pairwise distance `d (approxRun x) (exactRun y)` satisfies the exact
affine bound `gainProduct * d x y + defectSeries`. -/
theorem multilevel_pair_simulation {α : Type*} (d : α → α → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (steps : List (LevelBound × (α → α) × (α → α))) (x₀ y₀ : α)
    (hstep : ∀ p ∈ steps, ∀ x y,
      d (p.2.2 x) (p.2.2 y) ≤ p.1.gain * d x y ∧
      d (p.2.1 x) (p.2.2 x) ≤ p.1.defect) :
    d (steps.foldl (fun x p => p.2.1 x) x₀) (steps.foldl (fun y p => p.2.2 y) y₀) ≤
      gainProduct (steps.map Prod.fst) * d x₀ y₀ + defectSeries (steps.map Prod.fst) := by
  let pairSteps : List (LevelBound × ((α × α) → (α × α))) :=
    steps.map fun p => (p.1, fun xy => (p.2.1 xy.1, p.2.2 xy.2))
  have hfold :
      (pairSteps.foldl (fun xy q => q.2 xy) (x₀, y₀)) =
        (steps.foldl (fun x p => p.2.1 x) x₀, steps.foldl (fun y p => p.2.2 y) y₀) := by
    clear hstep
    induction steps generalizing x₀ y₀ with
    | nil => rfl
    | cons p rest ih => simpa [pairSteps] using ih (p.2.1 x₀) (p.2.2 y₀)
  have hmap : pairSteps.map Prod.fst = steps.map Prod.fst := by
    simp [pairSteps, List.map_map]
  have hbound := multilevel_error_bound (fun xy : α × α => d xy.1 xy.2) pairSteps (x₀, y₀) (by
    intro q hq xy
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    rcases hstep p hp xy.1 xy.2 with ⟨hLip, hDef⟩
    exact (htri _ (p.2.2 xy.1) _).trans (by linarith))
  simpa [hfold, hmap] using hbound

/-! ### Singleton Clamped Multilevel Non-Uniqueness Lift -/

/-- Lift the `α = 0` inside-clamped fixed-point non-uniqueness directly to a `1 × 1` grid with
`k` iterations and same-size coarse-to-fine resize. -/
theorem clamped_grid_singleton_fixedPoint_continuum {εr f : ℝ} (hε : 0 < εr)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    let data : GridData 1 1 :=
      { alpha := fun _ => 0, image := fun _ => 0, epsilonR := εr, omega := 0 }
    let s : GridState 1 1 := fun _ => mkLocalUnknown f 0
    (data.clampedGridStep^[k] (resizeGridState Nat.zero_lt_one Nat.zero_lt_one s)) = s := by
  intro data s
  rw [resizeGridState_self]
  have hone : data.clampedGridStep s = s := by
    funext p
    have ha : GridAssumptions data := ⟨hε, le_rfl, le_rfl, fun _ => by norm_num [data]⟩
    haveI := data.coreAssumptions ha s p
    have h0 := (data.localCtx s p).closedFormSolution_alpha_zero rfl
    have h4ε : 4 * εr ≠ 0 := by linarith
    have hcard : Fintype.card Direction4 = 4 := rfl
    ext i; fin_cases i
    · change clamp01Scalar (foreground (data.localCtx s p).closedFormSolution) = f
      rw [h0.1]
      have hm : (data.localCtx s p).effForegroundMean = f := by
        simp only [GridData.localCtx, data, s, LocalContext.effForegroundMean,
          LocalContext.effForegroundSum, LocalContext.effWeight, LocalContext.totalWeight,
          LocalContext.foregroundSum, LocalContext.neighborWeight, foreground_mkLocalUnknown]
        have hsum1 : (∑ _ : Direction4, (εr + 0 * |(0 : ℝ) - 0|) * f) = (4 * εr) * f := by
          simp [hcard]; ring
        have hsum2 : (∑ _ : Direction4, (εr + 0 * |(0 : ℝ) - 0|)) = 4 * εr := by
          simp [hcard]
        rw [hsum1, hsum2]; field_simp [h4ε]; ring
      rw [hm, clamp01Scalar_eq_self hf.1 hf.2]
    · change clamp01Scalar (background (data.localCtx s p).closedFormSolution) = 0
      rw [h0.2]
      have hm : (data.localCtx s p).effBackgroundMean = 0 := by
        simp [GridData.localCtx, data, s, LocalContext.effBackgroundMean,
          LocalContext.effBackgroundSum, LocalContext.backgroundSum]
      rw [hm]; simp [GridData.localCtx, data, clamp01Scalar]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hone]

end FastMLFE2
