import ExactCVP.ReleaseTotalWidthForest

/-!
# Boundary cases of the full-rank width argument

The numerical tests of the search use small ranks outside the large-rank
dispatcher. The symbolic tests exercise the width bounds under the
dispatcher's actual hypotheses.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RationalChart
open RecursiveWidth (Path PathBounds bitCount forestBits build_support_iff)

variable {p n d W b : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}

/-- No matrix or scale can pass the filter if the saving exceeds the rank. -/
theorem impossible_saving (A : Spec.Basis p n) (hd : n < 16*d) :
    GridSolve.positions A d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q mem
  exact hd.not_ge ((Nat.le_add_left ..).trans (position_spec mem).2)

/-- At equality the cut is full. Every public path returns the zero row
with zero calls, even without a regime or independence premise. -/
theorem tight_saving (mem : q ∈ GridSolve.positions A d) (tight : 16*d = n)
    (t : Fin p → ℚ) (b : ℕ) :
    0 < q ∧ (Projector.step A q n).cut.val = n ∧
      RecPlan.build RecPlan.fair n b A t q = PMF.pure [fun _ => 0] ∧
      ∀ ys ts, Path n b (n+1) A t q ys ts →
        ys = [fun _ => 0] ∧ ts = [] ∧ bitCount ts = 0 := by
  obtain ⟨pos, saved⟩ := position_spec mem
  have full : (Projector.step A q n).cut.val = n := by
    have := (Projector.step A q n).cut.isLt
    omega
  refine ⟨pos, full, RecursiveWidth.full_cut full b t, fun ys ts path => ?_⟩
  cases path with
  | terminal => exact ⟨rfl, rfl, rfl⟩
  | more move _ _ =>
    rw [(Projector.step_none_iff A q n).mpr full] at move
    contradiction

/-- The empty instance really has a positive grid square. Its only
position survives at d = 0 and is removed at d = 1. -/
theorem empty_grid :
    let A : Spec.Basis 0 0 := fun i => Fin.elim0 i
    let q : ℚ := ⟨1, 4, by decide, by decide⟩
    GridSolve.positions A 0 = [q] ∧ GridSolve.positions A 1 = [] ∧
      0 < q ∧ Spine.Fits (gridWidth 0 0 0) q := by
  intro A q
  have eq : GridSolve.positions A 0 = [q] := by decide +kernel
  have mem : q ∈ GridSolve.positions A 0 := eq.symm ▸ List.mem_singleton_self _
  exact ⟨eq, impossible_saving A (by decide), (position_spec mem).1,
    position_fit (fun i => Fin.elim0 i) mem⟩

/-- A diagonal basis whose second column witnesses failure of reduction.
The current and successor cuts are respectively zero and full. -/
def longFirst : Spec.Basis 2 2 := fun i j =>
  if i = j then Exact.integer (if i.val = 0 then 4294967296 else 1) else Exact.zero

theorem longFirst_independent : LinearIndependent ℚ longFirst.col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  intro i
  rw [← Projector.squares_eq]
  fin_cases i <;> decide +kernel

theorem longFirst_not_reduced : ¬ Projector.Reduced longFirst := by
  intro red
  let z : Fin 2 → ℤ := fun j => if j.val = 1 then 1 else 0
  have nz : z ≠ 0 := fun eq => (by decide : (1 : ℤ) ≠ 0) (congrFun eq 1)
  have bad := red 0 z nz
  change Projector.squares longFirst 0 ≤
    4 * CVPBase.Distance.squared (Projector.image longFirst 0) 0 z at bad
  rw [Projector.image_zero, ← TableRows.score_eq] at bad
  exact (by decide +kernel : ¬ Projector.squares longFirst 0 ≤
    4 * TableRows.score longFirst 0 z) bad

/-- A concrete failed build on that basis, including its actual last
tape. Progress is tested independently of the large-rank dispatch test. -/
theorem longFirst_failure :
    let A := longFirst
    let t : Fin 2 → ℚ := fun _ => Exact.zero
    let z := Projector.step A 1 2
    let u := Exact.integer 288230376151711744
    let B := Projector.image A z.cut.val
    z.index = 1 ∧ z.cut.val = 0 ∧ z.variance = some u ∧
      (Projector.step B u 2).cut.val = 2 ∧
      [] ∈ (RecPlan.build RecPlan.fair 2 0 A t 1).support ∧
      ∃ ts, Path 2 0 3 A t 1 [] ts ∧ ts.length = 1 := by
  intro A t z u B
  have first : z.index = 1 ∧ z.cut.val = 0 ∧ z.variance = some u := by decide +kernel
  have last : (Projector.step B u 2).cut.val = 2 := by
    unfold B
    rw [first.2.1, Projector.image_zero]
    decide +kernel
  have endCut : (Projector.step B u 2).cut.val = 2-z.cut.val := by rw [last, first.2.1]
  have stop := (Projector.step_none_iff B u 2).mpr endCut
  have tail : Path 2 0 2 B (projectOff A z.cut.val t) u [fun _ => 0] [] := .terminal stop
  have path := Path.more (t := t) first.2.2 tail (fun _ => false)
  rw [RecursiveWidth.false_tape] at path
  exact ⟨first.1, first.2.1, first.2.2, last, path.support, _, path, rfl⟩

/-- The same unreduced matrix is a valid rectangular input to the
large-rank theorem at any valid original budget. The 33-bit input bound
covers the large first entry, the unit variance and the zero target. -/
theorem longFirst_paths (ok : Regime.Valid c n) (b f : ℕ) :
    let t : Fin 2 → ℚ := fun _ => Exact.zero
    (∃ ys ts, Path n b f longFirst t 1 ys ts) ∧
      ∀ ys ts, Path n b f longFirst t 1 ys ts → PathBounds 2 n 33 b ys ts := by
  intro t
  obtain ⟨ys, hys⟩ := (RecPlan.grow RecPlan.fair n b f longFirst t 1).support_nonempty
  refine ⟨⟨ys, RecursiveWidth.path_of_support hys⟩, fun ys ts path => ?_⟩
  have hm := (by decide : 2 ≤ 4).trans ok.rank
  have ha : ∀ i j, Spine.Fits 33 (longFirst i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> unfold Spine.Fits <;> decide +kernel
  exact all_paths ok hm longFirst_independent zero_lt_one ha
    (fun _ => by unfold Spine.Fits; decide +kernel) (by unfold Spine.Fits; decide +kernel) path

/-- Even if a grid build returns the empty table, a proper first cut
forces a nonempty tape list. All such lists satisfy the saved-rank bound. -/
theorem empty_result (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q)
    (proper : (Projector.step A q n).cut.val < n) (b : ℕ) :
    (∃ ts, Path n b (n+1) A t q [] ts) ∧
      ∀ ts, Path n b (n+1) A t q [] ts →
        0 < ts.length ∧ bitCount ts ≤ 2 * forestBits p n W b (n-16*d) := by
  refine ⟨build_support_iff.mp (RecursiveWidth.empty_mem_support_iff.mpr proper),
    fun ts path => ⟨?_, (position_paths ok hA ha ht mem hQ path).2⟩⟩
  generalize eq : ([] : List (Vec (n-(Projector.step A q n).cut.val))) = ys at path
  cases path with
  | terminal => contradiction
  | more => simp

/-- Exhaustion at zero fuel is covered even at a positive starting rank. -/
theorem exhausted_path (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (hq : 0 < q) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hQ : Spine.Fits W q) (b : ℕ) :
    PathBounds p n W b ([] : List (Vec (n-(Projector.step A q n).cut.val))) [] :=
  all_paths ok le_rfl hA hq ha ht hQ (.exhausted A t q)

end CVPRelease.TotalWidth
