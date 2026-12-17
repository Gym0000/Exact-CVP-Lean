import ExactCVP.ReleaseSpineBudgetSupport

/-!
# Boundary checks

The two-column fixture really traverses ranks 2, 2, 1. Even on its
simultaneously empty outputs, both internal controllers are charged.
-/

namespace CVPRelease.SpineBudget.Boundary

open Spine (Frame)
open SpineLaw (confidence edges rank joint terminal)
open RecPlan (fair)
open SpineRAM (front pivot bottom small)
open WindowStep (testA test_lengths)

variable {p n d : ℕ} {A : Spec.Basis p n} {q : ℚ}

/-- The comparison includes equality, including an exact full cut. -/
theorem threshold (eq : (Projector.step A q n).cut.val = 16*d) (pos : 0 < q)
    (t : Fin p → ℚ) (a : ℕ) :
    GridSolve.allowed A d q = true ∧ rank A q = residual n d ∧
    GridSolve.allowed A (d+1) q = false ∧ Payment A t q d a (backwards A q) := by
  have yes : GridSolve.allowed A d q = true := decide_eq_true eq.ge
  exact ⟨yes,congrArg (n - ·) eq,decide_eq_false (by omega : ¬16*(d+1) ≤
    (Projector.step A q n).cut.val),all_histories A t pos yes a⟩

theorem full_cut (eq : (Projector.step A q n).cut.val = n)
    (t : Fin p → ℚ) (base : Frame n → ℕ) :
    let back := backwards A q
    edges back = [] ∧ auxVolume base back = 0 ∧
    joint fair A t (confidence n) back = PMF.pure [terminal] ∧
    auxBits A t back [terminal] = 0 ∧ scans [terminal] = 1 ∧ words [terminal] = 0 := by
  have stop := SpineLaw.immediate_stop fair t (confidence n) eq
  rw [backwards_eq]
  dsimp only
  exact ⟨stop.2.1,by rw [auxVolume,stop.2.1]; rfl,stop.2.2.1,
    by rw [auxBits,stop.2.1]; rfl,rfl,rfl⟩

/-- No positive-rank launch is asserted by the rank-zero accounting. -/
theorem zero_rank (B : Spec.Basis p 0) (t : Fin p → ℚ) (pos : 0 < q) (addr : ℕ) :
    let back := backwards B q
    Payment B t q 0 0 back ∧ GridSolve.allowed B 1 q = false ∧
    (∀ base, auxVolume base back = 0) ∧
    joint fair B t (confidence 0) back = PMF.pure [terminal] ∧
    recordLimit 0 0 = 0 ∧ measure (fun _ => addr) back (original B q 0 0 addr) [terminal] = 577 ∧
    budget 0 0 0 = 577 ∧ ¬ (original B q 0 0 addr).Valid := by
  have cut := (Projector.step_empty B q 0).1
  obtain ⟨_,_,no,pay⟩ := threshold (d := 0) cut pos t 0
  intro back
  have aux := fun base => (full_cut cut t base).2.1
  refine ⟨pay,no,aux,(full_cut cut t (fun _ => addr)).2.2.1,by decide,?_,by decide,
    fun valid => (Nat.lt_irrefl 0) valid.1⟩
  rw [measure,aux,(original_eq ..).2.2.2]
  decide

/-- Even a proposed positive split of one is rejected at a zero cut. -/
theorem first_zero (pos : 0 < q) (hn : 0 < n) (eq : (Projector.step A q n).cut.val = 0)
    (t : Fin p → ℚ) (addr : ℕ) :
    GridSolve.allowed A 0 q = true ∧ GridSolve.allowed A 1 q = false ∧
    ∃ f g, (f,g) ∈ edges (backwards A q) ∧ g.cols = n ∧
      let x := ForestArgs.emitArgs n g.cols g.result.index addr
      Emission n 0 f g x ∧ x.aux = true ∧
      x.reps = Cover.repetitions n (Regime.pad n) (confidence n) ∧
      x.slots = rowLimit n 0 := by
  obtain ⟨yes,_,no,pay⟩ := threshold (d := 0) eq pos t 0
  obtain ⟨g,gs,split,_,_,cols,_⟩ := SpineLaw.zero_first t (confidence n) hn pos eq
  let f := Spine.call (CVPBase.gsLengthSq A) 0 q n
  have edge : (f,g) ∈ edges (backwards A q) := by
    rw [backwards_eq,split,edge_step]
    exact List.mem_append_right _ List.mem_cons_self
  have e := emission pay.law yes edge addr
  exact ⟨yes,no,f,g,edge,cols,e,rfl,e.trees.trans (by rw [cols]),e.slots.trans (by rw [cols];rfl)⟩

/-- Supported empty histories can be chosen at *all* nonterminal
positions simultaneously. The terminal singleton remains charged. -/
theorem empty_tables (A : Spec.Basis p n) (t : Fin p → ℚ) (pos : 0 < q)
    (ok : GridSolve.allowed A d q = true) :
    let back := backwards A q
    let h := List.replicate (edges back).length [] ++ [terminal]
    h ∈ (joint fair A t (confidence n) back).support ∧
    HistoryBounds A t q (confidence n) d back h ∧ scans h = 1 ∧ words h = 0 := by
  intro back h
  have law := backwards_law A t pos
  have hm := SpineLaw.empty_history law.trace t (confidence n)
  rw [List.reverse_reverse,List.length_tail,List.length_reverse,← SpineLaw.edges_length] at hm
  refine ⟨hm,history law ok hm,?_⟩
  unfold h scans words
  simp [ForestCost.total_eq,terminal]

theorem fixture_plan : backwards testA small = [bottom,pivot,front] := by
  rw [backwards_eq,test_lengths,SpineRAM.three_plan]
  rfl

theorem fixture_filter : GridSolve.allowed testA 0 small = true ∧
    GridSolve.allowed testA 1 small = false := by
  have cut : (Projector.step testA small 2).cut.val = 0 := by
    rw [← SpineLaw.initial_step,test_lengths]
    exact SpineLaw.three_scales.1
  exact ⟨decide_eq_true (Nat.zero_le _),decide_eq_false (by omega :
    ¬16*1 ≤ (Projector.step testA small 2).cut.val)⟩

/-- Numerical regression at all three actual records. The second
emission still uses the auxiliary mode at full rank. -/
theorem fixture_counts (base : Frame 2 → ℕ) :
    let back := backwards testA small
    let first := emitted base (pivot,bottom)
    let second := emitted base (front,pivot)
    edges back = [(pivot,bottom),(front,pivot)] ∧
    first.arrivals = 32 ∧ first.cap = 32 ∧ first.reps = 352 ∧
    second.arrivals = 64 ∧ second.cap = 64 ∧ second.reps = 384 ∧
    auxVolume base (back.take 1) = 0 ∧ auxVolume base (back.take 2) = 22880 ∧
    auxVolume base back = 72416 ∧ listVolume 2 0 2 = 33024 ∧
    recordLimit 2 0 = 38912 ∧ budget 2 0 2 = 188673 := by
  rw [fixture_plan]
  have same (e : Edge 2) : volume (emitted base e) = volume (emitted (fun _ => 0) e) := rfl
  have fixed (back : List (Frame 2)) : auxVolume base back = auxVolume (fun _ => 0) back :=
    congrArg (fun u => ForestCost.total u (edges back)) (funext same)
  dsimp only
  rw [fixed,fixed,fixed]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact (show (emitted (fun _ => 0) (pivot,bottom)).arrivals = 32 by decide)
  · exact (show (emitted (fun _ => 0) (pivot,bottom)).cap = 32 by decide)
  · exact (show (emitted (fun _ => 0) (pivot,bottom)).reps = 352 by decide)
  · exact (show (emitted (fun _ => 0) (front,pivot)).arrivals = 64 by decide)
  · exact (show (emitted (fun _ => 0) (front,pivot)).cap = 64 by decide)
  · exact (show (emitted (fun _ => 0) (front,pivot)).reps = 384 by decide)

/-- Empty samples still reserve the routing portion of the next tape.
The two observations and the terminal row belong to one supported draw. -/
theorem fixture_history (t : Fin 2 → ℚ) (base : Frame 2 → ℕ) (addr : ℕ) :
    let back := backwards testA small
    let h := [[],[],terminal]
    h ∈ (joint fair testA t (confidence 2) back).support ∧
    HistoryBounds testA t small (confidence 2) 0 back h ∧
    measure base back (original testA small 0 2 addr) h = 105441 ∧
    auxTape testA t pivot [] = 384 * (64 * (48 * 97)) ∧
    measure base back (original testA small 0 2 addr) h ≤ budget 2 0 2 := by
  have paid := empty_tables testA t (by decide : 0 < small) fixture_filter.1
  rw [fixture_plan] at paid ⊢
  intro back h
  have law := backwards_law testA t (by decide : 0 < small)
  rw [fixture_plan] at law
  refine ⟨paid.1,paid.2.1,?_,?_,measure_le law fixture_filter.1 paid.1 base addr 2⟩
  · have counts := fixture_counts base
    rw [fixture_plan] at counts
    rw [measure,(original_eq ..).2.2.2,counts.2.2.2.2.2.2.2.2.2.1]
    rfl
  · rw [auxTape,TableRows.tapeBits_eq,(SpineLaw.empty_marks _ _ _ _ _).1]
    rfl

end CVPRelease.SpineBudget.Boundary
