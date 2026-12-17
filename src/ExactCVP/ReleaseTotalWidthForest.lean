import ExactCVP.ReleaseTotalWidthShear

/-!
# From recursive tapes to the supported original-coordinate roots

The final request in Forest.program depends on the suffix returned by
the recursive build. The support characterization here keeps that exact
dependency and the caller's actual increase in confidence.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RecPlan
open RecursiveWidth (Path build_support_iff increment width)

variable {p n d m W b a R : ℕ} {c : CVP.Parameters.Schedule}
    {t : Fin p → ℚ} {v : ℚ}

/-- A zero cut with no shear rows only selects an existing row, or
returns zero for an empty list. It costs no extra coefficient bits. -/
theorem zero_cut_reader {k U : ℕ} (B : Spec.Basis p (15*0+m)) (hk : k ≤ 15*0+m)
    (zero : k = 0) (t : Fin p → ℚ) (v : ℚ) (n i J : ℕ)
    (ys : List (Vec (15*0+m-k))) (hy : ∀ y ∈ ys, ForestBound.Fits U y) :
    let reader := SeriesRows.prepare B hk t v n i J ys
    ∀ M x, ForestBound.Fits U (reader.read M x) := by
  subst k
  unfold SeriesRows.prepare
  split
  · intro reader M x
    simp only [reader, SeriesReader.reader, SeriesReader.indexed, IntegerTable.program, IntegerTable.onTape,
      ShearedLeaf.reconstruct, Shear.applyT_eq, Shear.T_aux, Matrix.one_mulVec,
      RationalReader.input]
    intro j
    rw [ChartBasis.concat_of_le _ _ j (Nat.zero_le _)]
    exact hy _ (List.get_mem ..) _
  · exact fun _ _ _ => Nat.pow_pos (by decide : 0 < 2)

section Split

variable {A : Spec.Basis p (15*d+m)} {xs : List (Vec (15*d+m))}

/-- Exact support, with no rank or variance restriction. Every child path
and every string of the resulting length is possible. -/
theorem forest_support_iff :
    xs ∈ (Forest.program A t v fair n a R b).support ↔
      ∃ child ts, Path n (b+Regime.logarithm n) (15*d+m+1) A t v child ts ∧
        let z := Projector.step A v n
        let j := Forest.depth A v n
        let w := Regime.pad n
        let reader := SeriesRows.prepare A (Nat.le_of_lt_succ z.cut.isLt) t v n z.index (j+1) child
        ∃ x : Front.Bits (Front.totalBits d m (15*d+m) j w reader.count R),
          Front.execute Shear.splitCoeffs Shear.splitIndex j a w R reader.read x = xs := by
  constructor
  · intro h
    obtain ⟨child, hc, hx⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨ts, path⟩ := build_support_iff.mp hc
    rw [Forest.forest, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hx
    obtain ⟨x, _, eq⟩ := hx
    exact ⟨child, ts, path, x, eq⟩
  · rintro ⟨child, ts, path, x, eq⟩
    refine (PMF.mem_support_bind_iff ..).mpr ⟨child, path.support, ?_⟩
    rw [Forest.forest, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
    exact ⟨x, TableRows.uniform_mem x, eq⟩

/-- The top-level program can have a larger original rank budget than its
column count. One extra increment covers every reconstructed coefficient
and every intermediate average, independently of a, b and R. -/
theorem program_bounds (ok : Regime.Valid c n) (hm : 15*d+m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hx : xs ∈ (Forest.program A t v fair n a R b).support) :
    let r := 15*d+m-(Projector.step A v n).cut.val
    let U := (r+1) * increment p n W
    U ≤ 72 * (p+n+W+1)^11 ∧ xs.length ≤ R * 2^(a+19*d+4*Regime.pad n) ∧
      ∀ y ∈ xs, ForestBound.Fits U y := by
  obtain ⟨child, ts, path, x, rfl⟩ := forest_support_iff.mp hx
  have bound := shear_paths ok hm hA hv ha ht hV path a R
  obtain ⟨_, len, roots⟩ := bound.2.2.2 x
  have calls := (all_paths ok hm hA hv ha ht hV path).calls
  refine ⟨lift_le_polynomial p W ((Nat.sub_le ..).trans hm), len, fun y hy => ?_⟩
  exact ForestBound.fits_iff_size.mpr fun i =>
    ((roots y hy).size i).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ calls))

/-- A positive first cut pays for the lift. In the zero-cut case the
same width is sufficient when the left block is empty, as it must be
for every retained grid position with that cut. -/
theorem program_width (ok : Regime.Valid c n) (hm : 15*d+m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hz : (Projector.step A v n).cut.val = 0 → d = 0)
    (hx : xs ∈ (Forest.program A t v fair n a R b).support) :
    ∀ y ∈ xs, ForestBound.Fits (width p n W) y := by
  by_cases zero : (Projector.step A v n).cut.val = 0
  · obtain rfl := hz zero
    obtain ⟨child, ts, path, x, rfl⟩ := forest_support_iff.mp hx
    have table := build_bounds ok hm hA hv ha ht hV path.support
    let z := Projector.step A v n
    let j := Forest.depth A v n
    have marks := zero_cut_reader A (Nat.le_of_lt_succ z.cut.isLt) zero t v n z.index
      (j+1) child table.fits
    exact ForestBound.execute Shear.splitCoeffs Shear.splitIndex j a (Regime.pad n) R marks x
  · have roots := (program_bounds ok hm hA hv ha ht hV hx).2.2
    have le : 15*d+m-(Projector.step A v n).cut.val+1 ≤ n := by
      have := (Projector.step A v n).cut.isLt
      omega
    exact fun y hy => ForestBound.fits_iff_size.mpr fun i =>
      ((roots y hy).size i).trans (Nat.mul_le_mul_right _ le)

end Split

section General

variable {A : Spec.Basis p n} {xs : List (Vec n)}

/-- Transport the bound through the actual runtime column split. The
invalid-descriptor branch produces no rows. -/
theorem general_bounds (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hx : xs ∈ (GeneralForest.run fair d A t v a R b).support) :
    ∀ y ∈ xs, ForestBound.Fits ((n-(Projector.step A v n).cut.val+1) * increment p n W) y := by
  have transport {l k : ℕ} (e : 15*d+k = l) (B : Spec.Basis p l) (ys : List (Vec l))
      (valid : Regime.Valid c l) (full : LinearIndependent ℚ B.col)
      (fit : ∀ i j, Spine.Fits W (B i j))
      (hy : ys ∈ (GeneralForest.castCall fair p d k l e B t v a R b).support) :
      ∀ y ∈ ys, ForestBound.Fits ((l-(Projector.step B v l).cut.val+1) * increment p l W) y := by
    subst l
    exact (program_bounds valid le_rfl full hv fit ht hV hy).2.2
  unfold GeneralForest.run at hx
  split at hx
  · exact transport _ _ _ ok hA ha hx
  · obtain rfl : xs = [] := (PMF.mem_support_pure_iff ..).mp hx
    simp

/-- The actual raw list used by the shared driver, before correction.
The outer lift costs one increment in addition to the saved-rank cap. -/
theorem raw_bounds (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : v ∈ GridSolve.positions A d) (hV : Spine.Fits W v)
    (hx : xs ∈ (ForestInput.raw A t v fair d a b).support) :
    let U := (n-16*d+1) * increment p n W
    U ≤ 72 * (p+n+W+1)^11 ∧
      xs.length ≤ ForestInput.count n b * 2^(a+19*d+4*CVP.Parameters.padding n) ∧
      ∀ y ∈ xs, ∀ i, (y i).natAbs.size ≤ U ∧ (y i).natAbs < 2^U := by
  obtain ⟨hv, saved⟩ := position_spec mem
  have roots := general_bounds ok hA hv ha ht hV hx
  refine ⟨lift_le_polynomial p W (Nat.sub_le ..), GeneralForest.length A t v hx, ?_⟩
  intro y hy i
  have bound := ((roots y hy).size i).trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_sub_of_add_le saved)))
  exact ⟨bound, Nat.size_le.mp bound⟩

/-- At every retained position, including d = 0, all original-coordinate
raw roots fit the very same width as the recursive constructor. -/
theorem raw_width (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : v ∈ GridSolve.positions A d) (hV : Spine.Fits W v)
    (hx : xs ∈ (ForestInput.raw A t v fair d a b).support) :
    ∀ y ∈ xs, ∀ i, (y i).natAbs.size ≤ width p n W ∧ (y i).natAbs < 2^width p n W := by
  have transport {l k : ℕ} (e : 15*d+k = l) (B : Spec.Basis p l) (ys : List (Vec l))
      (valid : Regime.Valid c l) (full : LinearIndependent ℚ B.col)
      (fit : ∀ i j, Spine.Fits W (B i j)) (pos : v ∈ GridSolve.positions B d)
      (hy : ys ∈ (GeneralForest.castCall fair p d k l e B t v a (ForestInput.count l b)
        (b+2)).support) : ∀ y ∈ ys, ForestBound.Fits (width p l W) y := by
    subst l
    obtain ⟨hv, saved⟩ := position_spec pos
    exact program_width valid le_rfl full hv fit ht hV (by intro zero; omega) hy
  have eq : 15*d+(n-15*d) = n := by
    have := (position_spec mem).2
    omega
  rw [ForestInput.raw, GeneralForest.run, dite_eq_left eq] at hx
  have roots := transport eq A xs ok hA ha mem hx
  exact fun y hy i => ⟨(roots y hy).size i, roots y hy i⟩

end General
end CVPRelease.TotalWidth
