import ExactCVP.ReleaseReaderPriceBoundary

/-!
# A zero first cut at a real cold grid position

There is a single column. After the zero cut the auxiliary reader
runs at full rank on the terminal singleton. The original forest can
simultaneously get an empty child on that very same history.
-/

namespace CVPRelease.ReaderPrice.Boundary

open Spec (Basis cvpBits)
open SpineLaw (confidence rank joint top terminal read erase)
open SpineBudget (basis backwards)
open RecPlan (fair)
open CVP.Parameters (paper cold labels)
open RationalChart.Exact (integer)

def column : Basis 1 1 := fun _ _ => integer 1024

def negative : Fin 1 → ℚ := fun _ => integer (-7)

def fallback := basis column (fun _ => [])

def seed := GridSolve.decode (Grid.square (Grid.matrixWidth fallback 0))

theorem column_independent : LinearIndependent ℚ column.col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  intro i
  rw [← Projector.squares_eq]
  fin_cases i
  decide

theorem fallback_eq : fallback = column := by
  funext i j
  fin_cases i
  fin_cases j
  decide +kernel

theorem cut_zero : (Projector.step fallback seed 1).cut.val = 0 := by
  rw [seed,fallback_eq]
  decide

theorem seed_retained : seed ∈ GridSolve.positions fallback (cold paper 1) := first fallback

theorem two_frames :
    ∃ f g, frames fallback seed = [f,g] ∧ f.cut = 0 ∧ g.start = 0 ∧
      g.cols = 1 ∧ g.remaining = 0 := by
  have pay := cold_trial (c := paper) column_independent negative (fun _ => []) seed_retained
  have pos : 0 < seed := pay.source.positive
  let f := Spine.call (CVPBase.gsLengthSq fallback) 0 seed 1
  obtain ⟨g,gs,eq,_,start,cols,_,cut,_⟩ :=
    SpineLaw.zero_first negative (confidence 1) (by decide) pos cut_zero
  have hz : g.remaining = 0 := by rw [g.remaining_eq,cols]; omega
  have tr := Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg fallback) pos
  rw [eq] at tr
  have tail : Spine.Trace (CVPBase.gsLengthSq fallback) 1 (g :: gs) := by
    cases tr with
    | more _ _ next => exact next
  have size := SpineLaw.trace_length tail rfl
  rw [hz,List.length_cons] at size
  have nil : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  refine ⟨f,g,?_,?_,start,cols,hz⟩
  · rw [frames, show Projector.squares fallback = CVPBase.gsLengthSq fallback from
      funext (Projector.squares_eq fallback)]
    exact eq
  · unfold f Spine.Frame.cut
    rw [SpineLaw.initial_step]
    exact cut_zero

/-- On this particular supported failure, the zero-row dispatch and
the positive-length reader occur together. Neither can be discarded
by conditioning on eventual success. -/
theorem zero_cut (addr : ℕ) :
    let A := fallback
    let L := (cvpBits column negative).length
    let h : SpineLaw.History := [[],terminal]
    let e : 15*0+(1-15*0) = 1 := rfl
    let x := SpineBudget.original A seed 0 1 addr
    let j := rootJob A negative seed 1 addr e
    let C := rootRows A seed e (read (rank A seed) (top h))
    OnHistory A negative seed 0 1 L (frames A seed) h ∧
    Priced L j C ∧ C = [] ∧
    ForestSwitch.step x j.basis j.target j.Q C = VacantForest.reserve (ForestLoop.Batch.fromArgs x) ∧
    ∃ f g, frames A seed = [f,g] ∧ f.cut = 0 ∧ g.cols = 1 ∧ g.remaining = 0 ∧
      let arg := ForestArgs.emitArgs 1 g.cols g.result.index addr
      let job := auxJob A negative g addr
      let xs := auxRows A g (top (h.drop 1))
      let q := FreshForest.reader arg job.basis job.target job.Q xs (Nat.zero_lt_succ _)
      xs.length = 1 ∧ erase xs = terminal ∧
        HeadRate.readerSize q + q.reader.count ≤ price 1 L := by
  intro A L h e x j C
  obtain ⟨f,g,plan,zero,_,cols,rem⟩ := two_frames
  have tr : Trial A negative seed RationalChart.Exact.zero 0 1 L :=
    cold_trial (c := paper) column_independent negative (fun _ => []) seed_retained
  have supported : h ∈ (joint fair A negative (confidence 1) (backwards A seed)).support := by
    have empty := SpineLaw.empty_history tr.source.law.trace negative (confidence 1)
    rw [List.reverse_reverse] at empty
    have size : (backwards A seed).reverse.tail.length = 1 := by
      change (frames fallback seed).reverse.reverse.tail.length = 1
      rw [List.reverse_reverse,plan]
      rfl
    rw [size] at empty
    exact empty
  have run : OnHistory A negative seed 0 1 L (frames A seed) h := tr.histories _ supported
  have atG : (frames A seed)[1]? = some g := by unfold A; rw [plan]; rfl
  have aux := run.projected 1 g atG addr
  exact ⟨run,run.root addr,rfl,(vacant j C rfl).1,f,g,plan,zero,cols,rem,
    rfl,run.words 1 g atG,aux.total (Nat.zero_lt_succ _)⟩

/-- Exactly at the filter threshold n = 16*d, the original reader
may still have a nonzero shear dimension. It gets one zero-width row
and no auxiliary emissions. -/
theorem threshold {p n d : ℕ} {B : Basis p n} (full : LinearIndependent ℚ B.col)
    (t : Fin p → ℚ) (x : Greedy.Tapes n) (eq : 16*d = n)
    {Q : ℚ} (pos : Q ∈ GridSolve.positions (basis B x) d) (a addr : ℕ) :
    let A := basis B x
    let L := (cvpBits B t).length
    let back := backwards A Q
    let C : SpineLaw.Rows (rank A Q) := [fun _ => 0]
    ∃ e : 15*d+(n-15*d) = n,
      let arg := SpineBudget.original A Q d a addr
      let j := rootJob A t Q a addr e
      let xs := rootRows A Q e C
      let q := FreshForest.reader arg j.basis j.target j.Q xs (Nat.zero_lt_succ _)
      SpineLaw.edges back = [] ∧ xs.length = 1 ∧ EndLeaf.childWidth q.base = 0 ∧
      HeadRate.readerSize q + q.reader.count ≤ price n L := by
  intro A L back C
  have cert := (SpineBudget.replay_filtered full t x pos a).1
  have cut : (Projector.step A Q n).cut.val = n :=
    le_antisymm (Nat.le_of_lt_succ (Projector.step A Q n).cut.isLt) (eq.ge.trans cert.cut)
  have stop := SpineLaw.immediate_stop fair t (confidence n) cut
  have mem : C ∈ (RecPlan.build fair n (confidence n) A t Q).support := by
    rw [stop.2.2.2.2]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  have pay := (original cert cert.split mem addr).1
  refine ⟨cert.split,?_,rfl,?_,pay.total (Nat.zero_lt_succ _)⟩
  · unfold back
    rw [SpineBudget.backwards_eq]
    exact stop.2.1
  · apply Nat.eq_zero_of_le_zero
    apply HeadRate.child_iff.mpr
    intro i j
    have dim : 15*d+(n-15*d) -
        (Projector.step (fun u k => A u (Fin.cast cert.split k)) Q n).cut.val = 0 :=
      (residual cert.split A Q n).trans (by rw [cut,Nat.sub_self])
    exact (Fin.elim0 (Fin.cast dim j))

#print axioms column
#print axioms negative
#print axioms fallback
#print axioms seed
#print axioms column_independent
#print axioms fallback_eq
#print axioms cut_zero
#print axioms seed_retained
#print axioms two_frames
#print axioms zero_cut
#print axioms threshold

end CVPRelease.ReaderPrice.Boundary
