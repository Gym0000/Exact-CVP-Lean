import ExactCVP.ReleaseRisePriceCost

/-! # The counted child at each ordinal of the physical reverse traversal -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State)
open SpineLaw (confidence Table joint top)
open SpineBudget (Child residual rowLimit)
open RecPlan (fair)

variable {m n d j unit : ℕ} {x : Input m n} {entry u : State}
  {P : Program} {xs : Table}

theorem split_frames (hj : j < x.frames.length) :
    x.frames.reverse.reverse = x.frames.take j ++ x.frames[j] :: x.frames.drop (j+1) := by
  rw [List.reverse_reverse, ← List.drop_eq_getElem_cons hj, List.take_append_drop]

/-- Every table, even the singleton of stride zero, is a projection
of an entire supported experiment. Dropping j tables is chronological. -/
theorem dist_support_iff (hj : j < x.frames.length) :
    xs ∈ (x.dist j).support ↔
      ∃ history ∈ (joint fair x.A x.t (confidence n) x.frames.reverse).support,
        top (history.drop j) = xs := by
  have eq := SpineLaw.joint_drop x.A x.t (confidence n) (x.frames.take j)
    x.frames[j] (x.frames.drop (j+1))
  rw [← split_frames hj, List.reverse_reverse, List.length_take,
      min_eq_left hj.le, ← List.drop_eq_getElem_cons hj] at eq
  rw [Input.dist, ← SpineLaw.top_joint, ← eq, PMF.map_comp, PMF.mem_support_map_iff]
  rfl

/-- Child support in the recursive sampler, the count cap, its binary
width and the flat payload cap all use the same residual dimension. -/
structure Supported (x : Input m n) (d j : ℕ) (hj : j < x.frames.length)
    (xs : Table) : Prop where
  member : xs ∈ (x.dist j).support
  typed : Child x.A x.t (confidence n) x.frames[j] xs
  rank : x.frames[j].remaining ≤ residual n d
  rows : xs.length ≤ rowLimit n d
  count : xs.length.size ≤ ForestCost.indexCap n (confidence n) (residual n d)
  words : xs.flatten.length ≤ rowLimit n d * residual n d

theorem supported (pos : 0 < x.variance) (ok : GridSolve.allowed x.A d x.variance = true)
    (hj : j < x.frames.length) (mem : xs ∈ (x.dist j).support) :
    Supported x d j hj xs := by
  have law : SpineLaw.Agreement x.A x.t x.variance (confidence n) x.frames.reverse :=
    SpineLaw.agreement x.A x.t pos _
  obtain ⟨history,hm,rfl⟩ := (dist_support_iff hj).mp mem
  have typed := SpineBudget.child law (split_frames hj) hm
  rw [List.length_take,min_eq_left hj.le] at typed
  have le := (SpineBudget.outgoing law (show x.frames[j] ∈ x.frames.reverse.reverse by
    rw [List.reverse_reverse]; exact List.getElem_mem hj)).trans (SpineBudget.filter_cut ok).2.2
  have len := typed.length.trans (ForestCost.rows_mono _ _ le)
  exact ⟨mem,typed,le,len,typed.counter.trans (ForestCost.indexCap_mono _ _ le),
    typed.payload.trans_le (Nat.mul_le_mul len le)⟩

theorem count_le (n d : ℕ) :
    ForestCost.indexCap n (confidence n) (residual n d) ≤ 10*n+11 := by
  have pad := RecursiveWidth.pad_le n
  have log := SpineBudget.logarithm_le n
  have rank : residual n d ≤ n := Nat.sub_le ..
  rw [ForestCost.indexCap, ScalarBounds.bits_eq_size]
  have := Setup.size_self (residual n d + Regime.pad n + confidence n + 1)
  unfold confidence at *
  omega

theorem rowLimit_size (n d : ℕ) : (rowLimit n d).size ≤ 10*n+11 :=
  (Nat.size_le.mpr (ForestCost.rows_lt n (confidence n) (residual n d))).trans (count_le ..)

theorem turns_le (pos : 0 < x.variance) (ok : GridSolve.allowed x.A d x.variance = true) :
    x.frames.length - 1 ≤ residual n d := by
  have len := (SpineBudget.count (SpineLaw.agreement x.A x.t pos (confidence n))).2
  rw [SpineLaw.edges_length, List.length_reverse] at len
  exact len.trans (SpineBudget.filter_cut ok).2.2

variable {hj : j+1 < x.frames.length}

/-- Both endpoints of the very edge seen at the slot, selected by ordinal. -/
theorem edge (hi : j+1 < x.frames.length) :
    (x.frames[j]'(Nat.lt_of_succ_lt hi),x.frames[j+1]) ∈ SpineLaw.edges x.frames.reverse := by
  let i := x.frames.length - (j+2)
  have he : i+1 < x.frames.reverse.length := by rw [List.length_reverse]; unfold i; omega
  have a := SpineBudget.edge_at he
  rw [List.getElem_reverse, List.getElem_reverse] at a
  simpa only [show x.frames.length-1-(i+1) = j by unfold i; omega,
    show x.frames.length-1-i = j+1 by unfold i; omega] using a

theorem emission (pos : 0 < x.variance) (ok : GridSolve.allowed x.A d x.variance = true)
    (hi : j+1 < x.frames.length) (addr : ℕ) :
    let f := x.frames[j]'(Nat.lt_of_succ_lt hi)
    let g := x.frames[j+1]
    SpineBudget.Emission n d f g (ForestArgs.emitArgs n g.cols g.result.index addr) :=
  SpineBudget.emission (SpineLaw.agreement x.A x.t pos (confidence n)) ok (edge hi) addr

/-- This conclusion refers to the table and counter read at the installed slot.
The filter is applied only once, to the original positive variance. -/
theorem incoming (h : Start x entry) (ok : GridSolve.allowed x.A d x.variance = true)
    (r : Request x P entry unit j hj xs u) :
    child u.mem = xs ∧ Supported x d (j+1) hj (child u.mem) ∧
    (u.mem 168).toNat = xs.length ∧ (u.mem 168).toNat ≤ rowLimit n d ∧
    childRank u.mem = x.frames[j+1].remaining ∧
    base u.mem + xs.length * childRank u.mem ≤ free u.mem := by
  have a := supported h.variance ok hj r.member
  have rank : childRank u.mem = x.frames[j+1].remaining := by
    rw [childRank,r.current.loaded.cols,r.current.loaded.cut,
      Int.toNat_natCast,Int.toNat_natCast,Spine.Frame.remaining_eq]
  rw [r.child_eq, r.bank.table.count, Int.toNat_natCast,rank]
  exact ⟨rfl,a,rfl,a.rows,rfl,(r.bank.table.typed a.typed.width).2⟩

#print axioms dist_support_iff
#print axioms supported
#print axioms count_le
#print axioms rowLimit_size
#print axioms turns_le
#print axioms emission
#print axioms incoming
end CVPRelease.RisePrice
