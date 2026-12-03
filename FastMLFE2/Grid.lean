import Mathlib.Data.Fintype.Card
import FastMLFE2.Iteration

namespace FastMLFE2

/-!
# 2D Four-Connected Grid, Locality, Channel Reuse, and Iteration Invariance

Models both:
- the boundary-clamped 4-neighbor stencil (`clampedNeighbor`, matching C++/CUDA/PyMatting and
  well-defined on all grids `h ≥ 1, w ≥ 1`, including `1 × 1`), and
- the strict in-bounds stencil (`ValidDir`, with a unified nonemptiness proof for `2 ≤ h ∨ 2 ≤ w`
  and interior equivalence `ValidDir p ≃ Direction4`).

Proves:
- **Channel Reuse**: `neighborWeight`, `totalWeight`, `weightedMeanDenom`, and `normalMatrix`
  depend only on `(α, ε_r, ω, λ)`, certifying shared RGB factorization.
- **Iteration Invariance**: the same quantities are invariant across all solver iterations.
- **Stencil Locality & `k`-Hop Propagation Radius**: `k` simultaneous grid updates at pixel `p`
  depend solely on the initial state in `kHop k p`.
-/

/-- Four cardinal neighbor directions on a 2D image grid. -/
inductive Direction4 where
  | left | right | up | down
  deriving DecidableEq, Repr

instance : Fintype Direction4 where
  elems := {.left, .right, .up, .down}
  complete := by intro d; cases d <;> simp

instance : Nonempty Direction4 := ⟨.left⟩

/-- A pixel coordinate `(y, x)` on an `h × w` grid. -/
abbrev Pixel (h w : ℕ) := Fin h × Fin w

/-- A per-pixel `(F, B)` field on an `h × w` grid. -/
abbrev GridState (h w : ℕ) := Pixel h w → LocalUnknown

/-- Boundary-clamped 4-neighbor lookup (matches C++/CUDA/PyMatting on all `h ≥ 1, w ≥ 1`). -/
def clampedNeighbor {h w : ℕ} (p : Pixel h w) (d : Direction4) : Pixel h w :=
  match d with
  | .left  => (p.1, ⟨p.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩)
  | .right => (p.1, if hr : p.2.val + 1 < w then ⟨p.2.val + 1, hr⟩ else p.2)
  | .up    => (⟨p.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩, p.2)
  | .down  => (if hd : p.1.val + 1 < h then ⟨p.1.val + 1, hd⟩ else p.1, p.2)

/-- Strict in-bounds 4-neighbor lookup (`none` when stepping outside `[0, h) × [0, w)`). -/
def strictNeighbor? {h w : ℕ} (p : Pixel h w) (d : Direction4) : Option (Pixel h w) :=
  match d with
  | .left  => if 0 < p.2.val then some (clampedNeighbor p .left) else none
  | .right => if p.2.val + 1 < w then some (clampedNeighbor p .right) else none
  | .up    => if 0 < p.1.val then some (clampedNeighbor p .up) else none
  | .down  => if p.1.val + 1 < h then some (clampedNeighbor p .down) else none

/-- Valid in-bounds directions at pixel `p`. -/
abbrev ValidDir {h w : ℕ} (p : Pixel h w) := { d : Direction4 // (strictNeighbor? p d).isSome }

/-- Interior pixel predicate: all four cardinal neighbors are strictly in bounds. -/
def IsInterior {h w : ℕ} (p : Pixel h w) : Prop :=
  0 < p.1.val ∧ p.1.val + 1 < h ∧ 0 < p.2.val ∧ p.2.val + 1 < w

/-- Unified strict-neighbor nonemptiness: any grid with `h ≥ 2 ∨ w ≥ 2` has at least one strict
in-bounds neighbor at every pixel (replaces 9-case interior/edge/corner boilerplate). -/
theorem validDir_nonempty {h w : ℕ} (hsize : 2 ≤ h ∨ 2 ≤ w) (p : Pixel h w) :
    Nonempty (ValidDir p) := by
  rcases hsize with hh | hw
  · by_cases hy : 0 < p.1.val
    · exact ⟨⟨.up, by simp [strictNeighbor?, hy]⟩⟩
    · have h0 : p.1.val = 0 := Nat.eq_zero_of_not_pos hy
      exact ⟨⟨.down, by simp [strictNeighbor?, h0]; omega⟩⟩
  · by_cases hx : 0 < p.2.val
    · exact ⟨⟨.left, by simp [strictNeighbor?, hx]⟩⟩
    · have h0 : p.2.val = 0 := Nat.eq_zero_of_not_pos hx
      exact ⟨⟨.right, by simp [strictNeighbor?, h0]; omega⟩⟩

/-- On interior pixels, `strictNeighbor?` agrees identically with `clampedNeighbor` in all four
directions, yielding an equivalence `ValidDir p ≃ Direction4`. -/
theorem interior_strictNeighbor_eq_clamped {h w : ℕ} {p : Pixel h w} (hp : IsInterior p)
    (d : Direction4) :
    strictNeighbor? p d = some (clampedNeighbor p d) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  cases d <;> simp [strictNeighbor?, h1, h2, h3, h4]

def interiorValidDirEquiv {h w : ℕ} {p : Pixel h w} (hp : IsInterior p) :
    ValidDir p ≃ Direction4 where
  toFun v := v.1
  invFun d := ⟨d, by rw [interior_strictNeighbor_eq_clamped hp d]; rfl⟩
  left_inv v := by ext; rfl
  right_inv _ := rfl

/-! ### Channel Reuse and Iteration Invariance -/

/-- Two local contexts share the same weight/matrix parameters `(α, ε_r, ω, λ)` even if their
image values or neighbor `(F, B)` states differ (across RGB channels or across iterations). -/
structure SameWeightData {ι : Type*} (c₁ c₂ : LocalContext ι) : Prop where
  alphaCenterEq : c₁.alphaCenter = c₂.alphaCenter
  alphaNeighborEq : c₁.alphaNeighbor = c₂.alphaNeighbor
  epsilonREq : c₁.epsilonR = c₂.epsilonR
  omegaEq : c₁.omega = c₂.omega
  anchorWeightEq : c₁.anchorWeight = c₂.anchorWeight

theorem SameWeightData.neighborWeight_eq {ι : Type*} {c₁ c₂ : LocalContext ι}
    (h : SameWeightData c₁ c₂) (j : ι) :
    c₁.neighborWeight j = c₂.neighborWeight j := by
  simp [LocalContext.neighborWeight, h.alphaCenterEq, h.alphaNeighborEq, h.epsilonREq, h.omegaEq]

theorem SameWeightData.totalWeight_eq {ι : Type*} [Fintype ι] {c₁ c₂ : LocalContext ι}
    (h : SameWeightData c₁ c₂) :
    c₁.totalWeight = c₂.totalWeight := by
  simp only [LocalContext.totalWeight]
  exact Finset.sum_congr rfl fun j _ => h.neighborWeight_eq j

theorem SameWeightData.effWeight_eq {ι : Type*} [Fintype ι] {c₁ c₂ : LocalContext ι}
    (h : SameWeightData c₁ c₂) :
    c₁.effWeight = c₂.effWeight := by
  simp [LocalContext.effWeight, h.totalWeight_eq, h.anchorWeightEq]

theorem SameWeightData.weightedMeanDenom_eq {ι : Type*} [Fintype ι] {c₁ c₂ : LocalContext ι}
    (h : SameWeightData c₁ c₂) :
    c₁.weightedMeanDenom = c₂.weightedMeanDenom := by
  simp [LocalContext.weightedMeanDenom, h.effWeight_eq, h.alphaCenterEq]

theorem SameWeightData.normalMatrix_eq {ι : Type*} [Fintype ι] {c₁ c₂ : LocalContext ι}
    (h : SameWeightData c₁ c₂) :
    c₁.normalMatrix = c₂.normalMatrix := by
  simp [LocalContext.normalMatrix, h.effWeight_eq, h.alphaCenterEq]

/-! ### Grid Data, Simultaneous Step, and `k`-Hop Propagation Radius -/

/-- Image, alpha matte, and solver hyperparameters on a single pyramid level `h × w`. -/
structure GridData (h w : ℕ) where
  alpha : Pixel h w → ℝ
  image : Pixel h w → ℝ
  epsilonR : ℝ
  omega : ℝ
  anchorWeight : ℝ := 0
  fgPrior : Pixel h w → ℝ := fun _ => 0
  bgPrior : Pixel h w → ℝ := fun _ => 0

/-- Global mathematical assumptions on a grid level. -/
structure GridAssumptions {h w : ℕ} (data : GridData h w) : Prop where
  epsilonRPos : 0 < data.epsilonR
  omegaNonneg : 0 ≤ data.omega
  anchorNonneg : 0 ≤ data.anchorWeight
  alphaMem : ∀ p, data.alpha p ∈ Set.Icc (0 : ℝ) 1

namespace GridData

/-- Local 4-neighbor context at pixel `p` given current state `state`. -/
def localCtx {h w : ℕ} (data : GridData h w) (state : GridState h w) (p : Pixel h w) :
    LocalContext Direction4 where
  alphaCenter := data.alpha p
  imageValue := data.image p
  alphaNeighbor d := data.alpha (clampedNeighbor p d)
  fgNeighbor d := foreground (state (clampedNeighbor p d))
  bgNeighbor d := background (state (clampedNeighbor p d))
  epsilonR := data.epsilonR
  omega := data.omega
  anchorWeight := data.anchorWeight
  fgPrior := data.fgPrior p
  bgPrior := data.bgPrior p

theorem coreAssumptions {h w : ℕ} {data : GridData h w} (ha : GridAssumptions data)
    (state : GridState h w) (p : Pixel h w) :
    CoreMathAssumptions (data.localCtx state p) where
  epsilonRPos := ha.epsilonRPos
  omegaNonneg := ha.omegaNonneg
  anchorNonneg := ha.anchorNonneg
  alphaCenterMem := ha.alphaMem p
  alphaNeighborMem d := ha.alphaMem (clampedNeighbor p d)
  nonemptyNeighbors := ⟨.left⟩

/-- **Iteration Invariance**: the local weight structure at pixel `p` is completely independent of
the current `(F, B)` iterate `state`. -/
theorem localCtx_sameWeightData_iter {h w : ℕ} (data : GridData h w)
    (s₁ s₂ : GridState h w) (p : Pixel h w) :
    SameWeightData (data.localCtx s₁ p) (data.localCtx s₂ p) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Channel Reuse**: two RGB channels sharing the same `alpha`, `epsilonR`, `omega`, and
`anchorWeight` have identical normal matrices and denominators at every pixel. -/
theorem localCtx_sameWeightData_channel {h w : ℕ} {d₁ d₂ : GridData h w}
    (hα : d₁.alpha = d₂.alpha) (hε : d₁.epsilonR = d₂.epsilonR)
    (hω : d₁.omega = d₂.omega) (hlam : d₁.anchorWeight = d₂.anchorWeight)
    (s₁ s₂ : GridState h w) (p : Pixel h w) :
    SameWeightData (d₁.localCtx s₁ p) (d₂.localCtx s₂ p) where
  alphaCenterEq := congrFun hα p
  alphaNeighborEq := funext fun dir => congrFun hα (clampedNeighbor p dir)
  epsilonREq := hε
  omegaEq := hω
  anchorWeightEq := hlam

/-- Simultaneous unclamped grid step: solve every pixel's local `2 × 2` system from `state`. -/
noncomputable def rawGridStep {h w : ℕ} (data : GridData h w) (state : GridState h w) :
    GridState h w :=
  fun p => (data.localCtx state p).closedFormSolution

/-- Simultaneous inside-clamped grid step (clamps each pixel output into `[0, 1]²`). -/
noncomputable def clampedGridStep {h w : ℕ} (data : GridData h w) (state : GridState h w) :
    GridState h w :=
  fun p => clamp01 ((data.localCtx state p).closedFormSolution)

/-- Every pixel updated by `rawGridStep` solves its local normal equation and is cost-stationary. -/
theorem rawGridStep_solves {h w : ℕ} {data : GridData h w} (ha : GridAssumptions data)
    (state : GridState h w) (p : Pixel h w) :
    (data.localCtx state p).SolvesNormalEquation (data.rawGridStep state p) ∧
    (data.localCtx state p).IsCostStationary (data.rawGridStep state p) := by
  haveI := data.coreAssumptions ha state p
  have hsol := (data.localCtx state p).closedFormSolution_solvesNormalEquation
  exact ⟨hsol, ((data.localCtx state p).isCostStationary_iff_solvesNormalEquation _).mpr hsol⟩

/-- `[0, 1]²` boxedness predicate on a grid state. -/
def IsBoxedState {h w : ℕ} (s : GridState h w) : Prop :=
  ∀ p, foreground (s p) ∈ Set.Icc (0 : ℝ) 1 ∧ background (s p) ∈ Set.Icc (0 : ℝ) 1

theorem clampedGridStep_boxed {h w : ℕ} (data : GridData h w) (state : GridState h w) :
    IsBoxedState (data.clampedGridStep state) :=
  fun _ => clamp01_mem _

/-! ### Red-Black Gauss-Seidel Sweep: Data-Race Freedom & Fixed-Point Equivalence -/

/-- Checkerboard parity `((y + x) % 2 == 0)` partitioning the 2D grid into red and black sites. -/
def isRed {h w : ℕ} (p : Pixel h w) : Bool := (p.1.val + p.2.val) % 2 == 0

/-- **Checkerboard Data-Race Freedom**: every distinct clamped neighbor has the opposite color!
Boundary self-loops (`clampedNeighbor p d = p`) only read `p` itself, so all same-color pixels
update in parallel without data races on both interior and boundary sites. -/
theorem clampedNeighbor_opposite_color {h w : ℕ} (p : Pixel h w) (d : Direction4)
    (hne : clampedNeighbor p d ≠ p) :
    isRed (clampedNeighbor p d) ≠ isRed p := by
  cases d <;> simp only [clampedNeighbor, isRed] at hne ⊢
  · have hpos : 0 < p.2.val := by
      by_contra h0; push_neg at h0
      have hx : p.2.val = 0 := Nat.eq_zero_of_le_zero h0
      apply hne; ext <;> simp [hx]
    intro heq
    have hiff : (p.1.val + (p.2.val - 1)) % 2 = 0 ↔ (p.1.val + p.2.val) % 2 = 0 := by
      simpa using congrArg (· = true) heq
    omega
  · split_ifs at hne ⊢ with hr
    · intro heq
      have hiff : (p.1.val + (p.2.val + 1)) % 2 = 0 ↔ (p.1.val + p.2.val) % 2 = 0 := by
        simpa using congrArg (· = true) heq
      omega
    · exact (hne rfl).elim
  · have hpos : 0 < p.1.val := by
      by_contra h0; push_neg at h0
      have hy : p.1.val = 0 := Nat.eq_zero_of_le_zero h0
      apply hne; ext <;> simp [hy]
    intro heq
    have hiff : (p.1.val - 1 + p.2.val) % 2 = 0 ↔ (p.1.val + p.2.val) % 2 = 0 := by
      simpa using congrArg (· = true) heq
    omega
  · split_ifs at hne ⊢ with hd
    · intro heq
      have hiff : (p.1.val + 1 + p.2.val) % 2 = 0 ↔ (p.1.val + p.2.val) % 2 = 0 := by
        simpa using congrArg (· = true) heq
      omega
    · exact (hne rfl).elim

/-- One Red-Black half-sweep updating only sites with `isRed p = color`. -/
noncomputable def redBlackHalfStep {h w : ℕ} (data : GridData h w) (color : Bool)
    (state : GridState h w) : GridState h w :=
  fun p => if isRed p = color then data.clampedGridStep state p else state p

/-- Full Red-Black Gauss-Seidel sweep (red half-step followed by black half-step),
matching `evaluation/cpp/solver.hpp` and `_gpu.py`. -/
noncomputable def redBlackStep {h w : ℕ} (data : GridData h w) (state : GridState h w) :
    GridState h w :=
  data.redBlackHalfStep false (data.redBlackHalfStep true state)

theorem redBlackStep_boxed {h w : ℕ} (data : GridData h w) (state : GridState h w) :
    IsBoxedState (data.redBlackStep state) := by
  intro p
  dsimp [redBlackStep, redBlackHalfStep]
  cases h : isRed p
  · simp only [↓reduceIte]; exact clamp01_mem _
  · simp only [Bool.true_eq_false, ↓reduceIte]; exact clamp01_mem _

/-- **Fixed-Point Equivalence**: Red-Black Gauss-Seidel and simultaneous clamped Jacobi share the
exact same fixed-point set on every grid `h, w ≥ 1` (including clamped boundaries). -/
theorem redBlackStep_fixedPoint_iff_clampedGridStep {h w : ℕ} (data : GridData h w)
    (s : GridState h w) :
    data.redBlackStep s = s ↔ data.clampedGridStep s = s := by
  constructor
  · intro hrb
    have hred_eq : data.redBlackHalfStep true s = s := by
      funext p
      by_cases hp : isRed p = true
      · have hne : isRed p ≠ false := by rw [hp]; decide
        have hstep : data.redBlackStep s p = s p := congrFun hrb p
        simpa [redBlackStep, redBlackHalfStep, hne] using hstep
      · simp [redBlackHalfStep, hp]
    funext p
    by_cases hp : isRed p = true
    · have := congrFun hred_eq p
      simpa [redBlackHalfStep, hp] using this
    · have hf : isRed p = false := by cases h : isRed p <;> simp_all
      have hstep : data.redBlackStep s p = s p := congrFun hrb p
      rw [redBlackStep, hred_eq] at hstep
      simpa [redBlackHalfStep, hf] using hstep
  · intro hjac
    have h1 : data.redBlackHalfStep true s = s := by
      funext p; dsimp [redBlackHalfStep]; split_ifs
      · exact congrFun hjac p
      · rfl
    have h2 : data.redBlackHalfStep false s = s := by
      funext p; dsimp [redBlackHalfStep]; split_ifs
      · exact congrFun hjac p
      · rfl
    rw [redBlackStep, h1, h2]

/-! ### Stencil Locality and `k`-Hop Propagation Radius -/

/-- Recursive `k`-hop neighborhood induced by the 4-connected stencil. -/
def kHop {h w : ℕ} : ℕ → Set (Pixel h w) → Set (Pixel h w)
  | 0, S => S
  | k + 1, S => kHop k { q | ∃ p ∈ S, ∃ d : Direction4, q = clampedNeighbor p d }

/-- Pointwise stencil locality: `localCtx` depends only on the 4 neighbors of `p`. -/
theorem localCtx_eq_of_neighbor_eq {h w : ℕ} (data : GridData h w)
    {s₁ s₂ : GridState h w} {p : Pixel h w}
    (hnb : ∀ d : Direction4, s₁ (clampedNeighbor p d) = s₂ (clampedNeighbor p d)) :
    data.localCtx s₁ p = data.localCtx s₂ p := by
  have hf : (fun d => foreground (s₁ (clampedNeighbor p d))) =
      (fun d => foreground (s₂ (clampedNeighbor p d))) := funext fun d => by rw [hnb d]
  have hb : (fun d => background (s₁ (clampedNeighbor p d))) =
      (fun d => background (s₂ (clampedNeighbor p d))) := funext fun d => by rw [hnb d]
  simp only [localCtx, hf, hb]

/-- **`k`-Hop Propagation Radius Theorem** (unified for any post-processing `post`, covering both
`rawGridStep` with `post := id` and `clampedGridStep` with `post := clamp01`): if two initial
states agree on `kHop k S`, then after `k` simultaneous steps they agree identically on `S`. -/
theorem gridStep_iterate_eq_on {h w : ℕ} (data : GridData h w)
    (post : LocalUnknown → LocalUnknown) :
    ∀ (k : ℕ) (S : Set (Pixel h w)) {s₁ s₂ : GridState h w},
      (∀ q ∈ kHop k S, s₁ q = s₂ q) →
      ∀ p ∈ S,
        ((fun s p => post (data.rawGridStep s p))^[k] s₁) p =
        ((fun s p => post (data.rawGridStep s p))^[k] s₂) p
  | 0, S, _, _, hEq, p, hp => hEq p hp
  | k + 1, S, s₁, s₂, hEq, p, hp => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hnb : ∀ d : Direction4,
        ((fun s q => post (data.rawGridStep s q))^[k] s₁) (clampedNeighbor p d) =
          ((fun s q => post (data.rawGridStep s q))^[k] s₂) (clampedNeighbor p d) := fun d =>
      gridStep_iterate_eq_on data post k
        { q | ∃ p' ∈ S, ∃ d' : Direction4, q = clampedNeighbor p' d' } hEq
        (clampedNeighbor p d) ⟨p, hp, d, rfl⟩
    exact congrArg (fun ctx => post ctx.closedFormSolution) (data.localCtx_eq_of_neighbor_eq hnb)

theorem clampedGridStep_iterate_eq_on {h w : ℕ} (data : GridData h w) (k : ℕ)
    (S : Set (Pixel h w)) {s₁ s₂ : GridState h w} (hEq : ∀ q ∈ kHop k S, s₁ q = s₂ q)
    (p : Pixel h w) (hp : p ∈ S) :
    (data.clampedGridStep^[k] s₁) p = (data.clampedGridStep^[k] s₂) p :=
  data.gridStep_iterate_eq_on clamp01 k S hEq p hp

end GridData

end FastMLFE2
