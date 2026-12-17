import ExactCVP.ReleaseRootDigitsReader

/-!
# Every raw root, before score filtering or deduplication

A uniform bound on marks propagates through the entire online history.
The support argument uses the law conditional on the supplied child.
In particular it imposes no relation between that child and a recursive call.
-/

namespace CVPRelease.RootDigits

open CVP CVP.IntegerAveraging CVP.Parameters
open Spec (Basis Coeff)

variable {m d r l n a R W V Y U : ℕ} {t : Fin m → ℚ} {Q : ℚ}

/-- All the rows actually returned by a child of this call, with their
residual dimension. No cardinality restriction is imposed. -/
abbrev Child (A : Basis m l) (Q : ℚ) (n : ℕ) :=
  List (Coeff (l-(Projector.step A Q n).cut.val))

variable {A : Basis m (15*d+r)} {xs : Child A Q n} {zs : List (Coeff (15*d+r))}

/-- The reader used by the forest, including its zero-count branch. -/
def sampler (A : Basis m (15*d+r)) (t : Fin m → ℚ) (Q : ℚ) (n : ℕ)
    (xs : Child A Q n) :=
  let z := Projector.step A Q n
  SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t Q n z.index (Forest.depth A Q n+1) xs

/-- Exact mark tape, arbitrary matrix, actual depth. -/
theorem sample_bound (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs) :
    ∀ M x, ForestBound.Fits (Y + increment m (15*d+r) n W V (Forest.depth A Q n+1))
      ((sampler A t Q n xs).read M x) :=
  mark full ha ht pos hv hn (Nat.le_of_lt_succ (Projector.step A Q n).cut.isLt)
    (levels A Q hn) hy

/-- This conclusion includes the complete clipped history, in addition
to the occurrence count and the output coefficient bound. -/
theorem tape (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs) (a R : ℕ) :
    let j := Forest.depth A Q n
    let w := padding n
    let reader := sampler A t Q n xs
    let order := Shear.order d r
    let B := Y + increment m (15*d+r) n W V (j+1)
    ∀ x : Front.Bits (Front.totalBits d r (15*d+r) j w reader.count R),
      let roots := Front.matrixRoots order j a w R reader.read x
      ForestBound.ForestFits B (fun z i => z (order.invFun i)) order.toFun a w
        (Front.readHistory j w R reader.read x) ∧
      roots.length ≤ R * 2^(a+19*d+4*w) ∧ Rows B roots := by
  intro j w reader order B x
  obtain ⟨hist, len, bound⟩ := ForestBound.matrixRoots_bounds order j a w R reader.read
    (W := B) (sample_bound full ha ht pos hv hn hy) x
  exact ⟨hist, len, fun z hz i => Nat.size_le.mpr (bound z hz i)⟩

/-- A list is supported precisely when some complete routing and mark
tape yields that ordered list, including all repeated occurrences. -/
theorem support_iff :
    zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support ↔
      ∃ x, Front.matrixRoots (Shear.order d r) (Forest.depth A Q n) a (padding n) R
        (sampler A t Q n xs).read x = zs := by
  rw [Forest.forest_law, PMF.mem_support_map_iff]
  exact ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, TableRows.uniform_mem x, e⟩⟩

/-- The sharp additive statement. One use of Y suffices for arbitrary
binary shear, independently of a, R and the number of supplied rows. -/
theorem forest (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    zs.length ≤ R * 2^(a+19*d+4*padding n) ∧
      Rows (Y + increment m (15*d+r) n W V (Forest.depth A Q n+1)) zs := by
  obtain ⟨x, rfl⟩ := support_iff.mp hz
  exact (tape full ha ht pos hv hn hy a R x).2

/-- A computable budget from the exact three scans on the input data. -/
def width (A : Basis m (15*d+r)) (t : Fin m → ℚ) (Q : ℚ) (n : ℕ)
    (xs : Child A Q n) : ℕ :=
  FinishRate.rowWidth xs + increment m (15*d+r) n (LevelBits.inputWidth A t)
    (ScalarBounds.ratBits Q) (Forest.depth A Q n+1)

theorem from_input (full : LinearIndependent ℚ A.col) (pos : 0 < Q) (hn : 0 < n)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    FinishRate.rowWidth zs ≤ width A t Q n xs := by
  obtain ⟨ha, ht⟩ := (LevelBits.inputWidth_le_iff (A := A) (t := t)).mp le_rfl
  have hv : Spine.Fits (ScalarBounds.ratBits Q) Q := CenterBits.fits_iff.mpr le_rfl
  exact rows_iff.mp (forest full ha ht pos hv hn (rows_iff.mpr le_rfl) hz).2

/-- No matrix or positivity assumptions are needed when the child is
empty. Even if roots are emitted, their magnitude needs zero bits. -/
theorem empty_child (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R []).support) :
    Rows 0 zs ∧ ∀ z ∈ zs, z = 0 := by
  obtain ⟨x, rfl⟩ := support_iff.mp hz
  have bound := (ForestBound.matrixRoots_bounds (W := 0) (Shear.order d r)
    (Forest.depth A Q n) a (padding n) R (sampler A t Q n []).read
    (fun _ _ _ => Nat.zero_lt_one) x).2.2
  refine ⟨fun z hz i => Nat.size_le.mpr (bound z hz i), ?_⟩
  intro z hz
  funext i
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bound z hz i)))

/-- Zero repetitions can be combined with any actual child. -/
theorem no_repetitions (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a 0 xs).support) :
    zs = [] := by
  obtain ⟨x, rfl⟩ := support_iff.mp hz
  have h := Front.matrixRoots_length (Shear.order d r) (Forest.depth A Q n) a
    (padding n) 0 (sampler A t Q n xs).read x
  rw [Nat.zero_mul] at h
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)

#print axioms sampler
#print axioms width
#print axioms sample_bound
#print axioms tape
#print axioms support_iff
#print axioms forest
#print axioms from_input
#print axioms empty_child
#print axioms no_repetitions

end CVPRelease.RootDigits
