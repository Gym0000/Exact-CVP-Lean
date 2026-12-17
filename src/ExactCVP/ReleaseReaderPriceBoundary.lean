import ExactCVP.ReleaseReaderPriceUse

/-! # Boundary checks for the common reader price -/

namespace CVPRelease.ReaderPrice.Boundary

open Spec (Basis cvpBits)
open SpineLaw (rank read erase reindex confidence)
open SpineBudget (basis)
open RecPlan (fair)
open CVP.Parameters (paper cold hot labels table)
open ActualTags (queries tolerance)
open SVPBoost.Boundary (matrix independent)
open InputBounds.Boundary (outside)

/-- Both signs are allowed, with strict exclusion at either endpoint.
The two equal rows must both survive the physical reindexing. -/
theorem signed_words :
    InRange 0 0 ∧ ¬ InRange 0 (-1) ∧ InRange 3 (-7) ∧ InRange 3 7 ∧
    ¬ InRange 3 (-8) ∧ ¬ InRange 3 8 ∧
    let z : SpineLaw.Table := [[-7,7],[-7,7]]
    let xs := reindex (EmitCast.rank 2) (read 2 z)
    erase xs = z ∧ (∀ x ∈ xs, ∀ i, InRange 3 (x i)) := by
  unfold InRange
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro z xs
  have signed : SpineBudget.Signed 3 z := by
    intro row hr a ha
    simp [z] at hr
    subst row
    simp at ha
    rcases ha with rfl | rfl <;> decide
  exact ⟨rfl,reindexed _ signed⟩

/-- A zero-dimensional wire has length four. Its one grid position
produces a nonempty singleton with no coefficient words. The sentinel
level is still counted in the actual size. -/
theorem rank_zero (B : Basis 0 0) (t : Fin 0 → ℚ) (x : Greedy.Tapes 0) (addr : ℕ) :
    let A := basis B x
    let Q : ℚ := 1/4
    let C : SpineLaw.Rows (rank A Q) := [fun _ => 0]
    let e : 15*0+(0-15*0) = 0 := rfl
    let j := rootJob A t Q 0 addr e
    let xs := rootRows A Q e C
    let q := FreshForest.reader (SpineBudget.original A Q 0 0 addr)
      j.basis j.target j.Q xs (by exact Nat.zero_lt_succ _)
    (cvpBits B t).length = 4 ∧ Q ∈ GridSolve.positions A 0 ∧
    Priced 4 j xs ∧ xs.length = 1 ∧ q.i = 0 ∧ q.J = 1 ∧ EndLeaf.childWidth q.base = 0 ∧
      HeadRate.readerSize q = 8 ∧ HeadRate.readerSize q + q.reader.count ≤ price 0 4 := by
  intro A Q C e j xs q
  have len := (InputBounds.Boundary.empty_shape B t).1
  have mem : Q ∈ GridSolve.positions A 0 := by
    rw [GridSolve.positions,(InputBounds.Boundary.empty_shape A t).2.1]
    exact List.mem_filter.mpr ⟨List.mem_singleton.mpr rfl,decide_eq_true (Nat.zero_le _)⟩
  have cert := (SpineBudget.replay_filtered
    (B := B) linearIndependent_empty_type t x mem 0).1
  rw [len] at cert
  have child : C ∈ (RecPlan.build fair 0 (confidence 0) A t Q).support := by
    rw [(SpineLaw.rank_zero fair A t Q (confidence 0)).2.1]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  have paid : Priced 4 j xs := (original cert e child addr).1
  refine ⟨len,mem,paid,rfl,rfl,rfl,rfl,?_,paid.total (Nat.zero_lt_succ _)⟩
  change 0 + 0 + 0 + 0 + 1 + (0+1) + (ScalarBounds.ratBits (1/4) + 1) + 1 + (0+1) = 8
  rw [show (1/4 : ℚ) = Pick.fraction 1 4 by rw [Pick.fraction_eq _ _ (by decide)]; norm_num]
  decide

/-- Every matrix has an actual initial grid entry when the split is
zero. This fact needs no approximation guarantee. -/
theorem first {p n : ℕ} (A : Basis p n) :
    GridSolve.decode (Grid.square (Grid.matrixWidth A 0)) ∈ GridSolve.positions A 0 := by
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,?_,rfl⟩,decide_eq_true (Nat.zero_le _)⟩
  exact List.mem_map.mpr ⟨_,Grid.mem_grid.mpr ⟨0,Nat.zero_le _,rfl⟩,rfl⟩

/-- A genuine rejecting greedy guest leaves this rectangular basis
unreduced. The cold request and both shifts are covered at a common
retained grid position, including for a target outside the span. -/
theorem failure (w : Fin 2 → Bool) :
    let x : Greedy.Tapes 2 := fun _ => []
    let A := basis matrix x
    let L := (cvpBits matrix outside).length
    let v := GridSolve.decode (Grid.square (Grid.matrixWidth A 0))
    ¬ Projector.Ready A 2 ∧ ¬ Projector.Reduced A ∧
      v ∈ GridSolve.positions A (cold paper 2) ∧ v ∈ GridSolve.positions A (hot paper 2) ∧
      Trial A outside v RationalChart.Exact.zero (cold paper 2) (2-labels paper 2) L ∧
      Trial A (queries A outside w).1 v (tolerance paper 2 v) (hot paper 2) (table 2) L ∧
      Trial A (queries A outside w).2 v (tolerance paper 2 v) (hot paper 2) (table 2) L := by
  intro x A L v
  obtain ⟨s,mem⟩ := (Greedy.law matrix (Driver.rounds 2) Greedy.Boundary.reject
    (fun _ _ => 1)).support_nonempty
  have no := ((PMF.toOuterMeasure_apply_eq_one_iff ..).mp
    (Greedy.Boundary.failure_mass (Driver.rounds 2)) mem).2
  rw [Greedy.Boundary.reject_output _ _ mem] at no
  have full := (Greedy.replay_represents matrix x independent 2).independent
  have hc : v ∈ GridSolve.positions A (cold paper 2) := first A
  have hh : v ∈ GridSolve.positions A (hot paper 2) := first A
  exact ⟨no,fun red => no ⟨full,red,le_rfl⟩,hc,hh,cold_trial independent outside x hc,
    warm_trials independent outside x (List.mem_filter.mp hc).1 hh w⟩

#print axioms signed_words
#print axioms rank_zero
#print axioms first
#print axioms failure

end CVPRelease.ReaderPrice.Boundary
