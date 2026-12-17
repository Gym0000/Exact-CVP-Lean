import ExactCVP.ReleaseRecursive
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseScheduledSpine

/-!
# Uniform parameters for the recursive table constructor

The dimension `n` is fixed before descending. At depth `a` we have used
`a` variance updates. If `r` columns remain after the current cut, then
`a + r ≤ n`. Thus even a zero first cut needs no special width allowance.
The final window scan gets one further variance increment.
-/

namespace CVPRelease.RecursiveWidth

open CVP.Parameters RationalChart LevelBits

variable {p m n W k a r : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v u : ℚ}

/-- The two index operations have the same value and differ only in proofs. -/
theorem suffixBasis_eq_image (A : Spec.Basis p m) (hk : k ≤ m) :
    ProjectionBits.suffixBasis A hk = Projector.image A k := rfl

/-- The original rank budget can be larger than the number of columns. -/
theorem start (hm : m ≤ n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i)) :
    ChainInput n W A t := by
  have H := (ChainInput.start hA ha ht).projections
  have le : ProjectionBits.poly p m W ≤ ProjectionBits.poly p n W := by
    rw [ProjectionBits.poly_eq, ProjectionBits.poly_eq]
    gcongr
  exact ⟨hm, hA, fun l hl i => (H.target l hl i).mono le,
    fun l hl j i => (H.column l hl j i).mono le, fun l hl => (H.normSq l hl).mono le,
    fun j i => (H.gs j i).mono le, fun j => (H.lengthSq j).mono le⟩

/-- Preserve the projection certificate on the precise arguments of `grow`. -/
theorem project (h : ChainInput n W A t) (hk : k ≤ m) :
    ChainInput n W (Projector.image A k) (projectOff A k t) := by
  rw [← suffixBasis_eq_image A hk]
  exact h.suffix hk

theorem pad_le (n : ℕ) : Regime.pad n ≤ n := by
  unfold Regime.pad
  split
  · exact Nat.zero_le _
  · have := Nat.div_le_self (n-1) (Regime.logarithm n)
    omega

theorem depth_le (ok : Regime.Valid c n) : maxDepth n ≤ n := by
  have h := ok.bits.trans ((Regime.pad_eq n).symm.trans_le (pad_le n))
  have le := Nat.le_mul_of_pos_left (maxDepth n) (Nat.succ_pos (2 * maxDepth n))
  exact le.trans ((Nat.le_add_right _ 4).trans h)

theorem variance_growth_le (ok : Regime.Valid c n) : Spine.growth n ≤ 5*n + 4 := by
  have hd := depth_le ok
  unfold maxDepth at hd
  have he : ell n ≤ ell n ^ 4 := Nat.le_self_pow (by decide) _
  rw [Spine.growth_eq]
  omega

/-- A common budget for squared lengths, the initial variance and its
first `a` updates. Each update adds at most `5*n+4` bits. -/
def varianceAt (p n W a : ℕ) : ℕ :=
  W + ProjectionBits.poly p n W + a * (5*n + 4)

/-- Reserve the extra scan even at the last frame. -/
def varianceCap (p n W : ℕ) : ℕ := varianceAt p n W (n+1)

/-- Cap on the blank-key width. All levels use the original precision. -/
def fieldCap (p n W : ℕ) : ℕ :=
  H p n (ProjectionBits.poly p n W) (varianceCap p n W) n

/-- One fixed polynomial is added to the suffix width at each emission. -/
def increment (p n W : ℕ) : ℕ :=
  chainGrowth p n W (varianceCap p n W) n (Nat.pow n 3)

/-- Bits of magnitude, excluding a separate sign. -/
def width (p n W : ℕ) : ℕ := n * increment p n W

theorem initial_fit (p n : ℕ) (h : Spine.Fits W v) : Spine.Fits (varianceAt p n W 0) v :=
  h.mono ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem variance_succ (ok : Regime.Valid c n) :
    varianceAt p n W a + Spine.growth n ≤ varianceAt p n W (a+1) := by
  unfold varianceAt
  rw [Nat.succ_mul a, ← Nat.add_assoc]
  exact Nat.add_le_add_left (variance_growth_le ok) _

theorem index_le (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hv : 0 < v) : (Projector.step A v n).index ≤ Pick.count n := by
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  exact (ready.step 0 hn hv).projection.window.index_le

/-- Use the actual first remaining squared length in the maximum. -/
theorem successor_fit (ok : Regime.Valid c n) (h : ChainInput n W A t)
    (red : Projector.Reduced A) (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v)
    (move : (Projector.step A v n).variance = some u) :
    Spine.Fits (varianceAt p n W (a+1)) u := by
  have ready : Projector.Ready A n := ⟨h.independent, red, h.cols⟩
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  obtain ⟨lt, _⟩ := (ready.step t hn hv).successor move
  let z := Projector.step A v n
  let j : Fin m := ⟨z.cut.val, lt⟩
  have hg : Spine.Fits (varianceAt p n W a) (Projector.squares A j) := by
    rw [Projector.squares_eq]
    exact (h.projections.lengthSq j).mono
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have eq : u = Pick.nextVariance v (Projector.squares A j) n z.index :=
    Option.some.inj (move.symm.trans (Pick.afterCut_some (Projector.squares A) v n z.index lt))
  rw [eq]
  exact (fit.next hg (index_le ok ready hv)).mono (variance_succ ok)

/-- The window in the actual reader, including the scan after the last update. -/
theorem window_fit (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v) (ha : a ≤ n) :
    Spine.Fits (varianceCap p n W) (Pick.qSq v n (Projector.step A v n).index) := by
  refine (fit.windows (index_le ok ready hv)).1.mono ((variance_succ ok).trans ?_)
  unfold varianceCap varianceAt
  gcongr

theorem window_pos (hv : 0 < v) (n i : ℕ) : 0 < Pick.qSq v n i := by
  have hp := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hv : (0:ℝ) < v)
  rw [← Rat.cast_pos (K := ℝ), Pick.cast_qSq (Real.sq_sqrt (Rat.cast_nonneg.mpr hv.le)).symm]
  exact sq_pos_of_pos (Pick.q_pos hp _ _)

/-- Depth of the forest in `emit`, including the root digit. -/
theorem level_le (ok : Regime.Valid c n) (ready : Projector.Ready A n) (hv : 0 < v) :
    24 * Regime.logarithm n * (Projector.step A v n).index - 1 + 1 ≤ maxDepth n := by
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  have win := (ready.step 0 hn hv).projection.window
  exact (RecPlan.order n hn win.index_pos).trans_le win.depth_le

/-- Use a single parameter on the diagonal of the field polynomial.
Expanding the two determinant bounds here keeps their dependence on the
input width linear at each application. -/
theorem fieldCap_diagonal (d : ℕ) : fieldCap d d d ≤ 32 * (d+1)^9 := by
  unfold fieldCap varianceCap varianceAt
  rw [H_eq]
  simp only [ProjectionBits.poly_eq]
  ring_nf
  omega

theorem fieldCap_le (p n W : ℕ) : fieldCap p n W ≤ 32 * (p+n+W+1)^9 := by
  let d := p+n+W
  have hp : p ≤ d := by omega
  have hn : n ≤ d := by omega
  have hw : W ≤ d := by omega
  have proj : ProjectionBits.poly p n W ≤ ProjectionBits.poly d d d := by
    rw [ProjectionBits.poly_eq, ProjectionBits.poly_eq]
    gcongr
  have hv : varianceCap p n W ≤ varianceCap d d d := by
    unfold varianceCap varianceAt
    gcongr
  exact (H_mono hp hn proj hv hn).trans (fieldCap_diagonal d)

/-- Additive growth on one return, with no level or width parameters
left to choose. -/
theorem increment_le (p n W : ℕ) : increment p n W ≤ 72 * (p+n+W+1)^10 := by
  let d := p+n+W
  have hn : n ≤ d := by omega
  have h := fieldCap_le p n W
  unfold increment chainGrowth
  rw [growth_eq, Nat.pow_eq]
  change n^2 + 2*(n+1)*fieldCap p n W + n*n^3 + 5*n + 2 + n ≤ _
  calc
    _ ≤ d^2 + 2*(d+1)*(32*(d+1)^9) + d*d^3 + 5*d + 2 + d := by gcongr
    _ ≤ 72 * (d+1)^10 := by ring_nf; omega

/-- A degree-eleven majorant in just the dimensions and initial width. -/
def polynomial (p n W : ℕ) : ℕ := 72 * Nat.pow (p+n+W+1) 11

theorem width_le_polynomial (p n W : ℕ) : width p n W ≤ polynomial p n W := by
  unfold polynomial
  rw [Nat.pow_eq, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ (p+n+W+1)]
  exact Nat.mul_le_mul (by omega : n ≤ p+n+W+1) (increment_le p n W)

end CVPRelease.RecursiveWidth
