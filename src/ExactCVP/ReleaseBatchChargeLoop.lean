import ExactCVP.ReleaseBatchChargeTurn

/-!
# Chronological evidence for the fixed batch program

A loop trace contains one physical iteration per optional reply. Its row
projection splits the actual run around a chosen iteration, so the store
certificate can be used at any row of any supported exit.
-/

namespace CVPRelease.BatchCharge

open LinftySVP.Algorithm (Program State EveryExecution run run_add)
open CVPRelease.Flow (Exit Segment)
open SVPBoost (Tape Reply)
open Spec (Basis svpBits)

variable {H S : Program} {site f p out d r b k base m : ℕ} {bs : List Bool}
  {s : State} {z : Exit (Tape r)} {Q : Basis m r}

/-- Consecutive iterations share the physical return state. The counter
and row address are indexed by the tail length and the current base. -/
inductive Loop (H S : Program) (site f p out d r b : ℕ) (bs : List Bool) :
    ℕ → State → Exit (Tape r) → Prop where
  | nil (base : ℕ) (s : State) : Loop H S site f p out d r b bs base s ⟨[], s, 0⟩
  | cons {base : ℕ} {s : State} {y : Exit (Reply r)} {z : Exit (Tape r)}
      (one : Iteration H S site f p out d r b bs z.value.length base s y)
      (rest : Loop H S site f p out d r b bs (base+r) y.state z) :
      Loop H S site f p out d r b bs base s ⟨y.value :: z.value, z.state, y.ticks + z.ticks⟩

theorem Loop.time (h : Loop H S site f p out d r b bs base s z) :
    z.state.time ≤ s.time + loopPrice f p site S.length bs.length b z.value := by
  induction h with
  | nil => simp [loopPrice]
  | cons one _ ih =>
    rw [loopPrice, ← Nat.add_assoc]
    exact ih.trans (Nat.add_le_add_right one.time _)

theorem Loop.reached (h : Loop H S site f p out d r b bs base s z) :
    z.state ∈ (run H z.ticks s).support := by
  induction h with
  | nil => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | cons one _ ih =>
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨_, one.reached, ih⟩

theorem Loop.row (h : Loop H S site f p out d r b bs base s z) (i : Fin z.value.length) :
    ∃ (a : State) (v : Exit (Reply r)) (pre post : ℕ),
      z.ticks = pre + (v.ticks + post) ∧ a ∈ (run H pre s).support ∧
      Iteration H S site f p out d r b bs (z.value.length - (i.val+1)) (base+i.val*r) a v ∧
      v.value = z.value.get i ∧ z.state ∈ (run H post v.state).support := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons base s y z one rest ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨s, y, 0, z.ticks, (Nat.zero_add _).symm, (PMF.mem_support_pure_iff ..).mpr rfl,
        ?_, rfl, rest.reached⟩
      simpa only [List.length_cons, Fin.val_zero, Nat.add_sub_cancel, Nat.zero_mul,
        Nat.add_zero] using one
    | succ i =>
      obtain ⟨a, v, pre, post, ticks, ha, it, value, last⟩ := ih i
      refine ⟨a, v, y.ticks + pre, post, ?_, ?_, ?_, value, last⟩
      · exact (congrArg (y.ticks + ·) ticks).trans (Nat.add_assoc ..).symm
      · rw [run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨_, one.reached, ha⟩
      · simp only [List.length_cons, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
          Nat.succ_mul, Nat.add_comm (i.val*r), ← Nat.add_assoc]
        exact it

/-- Strengthen the postcondition of the existing traversal. Its host,
invariant, kernel and uniform per-turn cost are unchanged. -/
theorem step (pl : Guest.Placed H site (Dyn.body site S))
    (bounded : EveryExecution S bs (b+1) b b (fun _ => True)) (f p out d r k : ℕ) :
    Traverse.Step { Dyn.driver H S site f p out d r k bs b with
      returned := fun _ s y => Iteration H S site f p out d r b bs
        ((s.mem 125).toNat - 1) (s.mem 126).toNat s y } := by
  constructor
  intro _ todo s initial
  change Dyn.Cursor site (Dyn.stop site S) f p out d r k bs (todo.length+1) s at initial
  obtain ⟨μ, seg, law, valid⟩ := one_turn pl bounded initial
  refine ⟨μ, seg, law, ?_⟩
  intro y hy
  obtain ⟨next, it⟩ := valid y hy
  refine ⟨next, ?_, it.time.trans (Nat.add_le_add_left (turn_le _ _ _ _ _ _ _ initial.enough) _)⟩
  change Iteration H S site f p out d r b bs ((s.mem 125).toNat - 1) (s.mem 126).toNat s y
  rw [initial.count, Int.toNat_natCast, Nat.add_sub_cancel]
  exact it

theorem loop_of_path {D : Traverse.Body Unit (Reply r)} {xs : List Unit}
    (record : ∀ i a v, D.returned i a v →
      Iteration H S site f p out d r b bs ((a.mem 125).toNat - 1) (a.mem 126).toNat a v)
    (path : Traverse.Path D xs s z) (count : s.mem 125 = (xs.length : ℤ))
    (ptr : s.mem 126 = (base : ℤ)) :
    Loop H S site f p out d r b bs base s z := by
  induction path generalizing base with
  | nil => exact .nil ..
  | @cons i is s y z turn rest ih =>
    have one := record i s y turn.post
    rw [count, ptr, Int.toNat_natCast, Int.toNat_natCast, List.length_cons,
      Nat.add_sub_cancel] at one
    have next : y.state.mem 126 = ((base+r : ℕ) : ℤ) := by rw [one.ptr, ptr, Nat.cast_add]
    exact .cons (by rw [rest.bound.1]; exact one) (ih one.remaining next)

/-- A refinement of Dyn.Complete with a full physical trace at every exit.
The prologue is the original two-instruction structured save. -/
structure Execution (H S : Program) (f p out d base b k : ℕ) (s : State)
    (Q : Basis m r) (μ : PMF (Exit (Tape r))) : Prop
    extends complete : Dyn.Complete H S f p out d base b k s Q μ where
  visits : ∀ y ∈ μ.support, ∃ t z,
    Parse.Visit (Parse.window f 0) SVPBoost.saveOps {14, 15} H s t ∧
    Loop H S (s.pc+2) f p out d r b (svpBits Q) base t z ∧ y = z.after 2

variable {μ : PMF (Exit (Tape r))}

theorem Execution.time (h : Execution H S f p out d base b k s Q μ) (hz : z ∈ μ.support) :
    z.state.time ≤ s.time + pathPrice f p s.pc S.length (svpBits Q).length b z.value := by
  obtain ⟨t, y, pre, trace, rfl⟩ := h.visits _ hz
  have first : t.time ≤ s.time + SVPBoost.blockPrice f (s.pc+2)*2 := by
    rw [SVPBoost.blockPrice_eq]
    exact pre.span.time
  exact (trace.time.trans (Nat.add_le_add_right first _)).trans_eq (Nat.add_assoc ..)

theorem Execution.row (h : Execution H S f p out d base b k s Q μ) (hz : z ∈ μ.support)
    (i : Fin z.value.length) :
    ∃ (a : State) (v : Exit (Reply r)) (pre post : ℕ),
      z.ticks = pre + (v.ticks + post) ∧ a ∈ (run H pre s).support ∧
      Iteration H S (s.pc+2) f p out d r b (svpBits Q) (k - (i.val+1)) (base+i.val*r) a v ∧
      v.value = z.value.get i ∧ z.state ∈ (run H post v.state).support := by
  have len := (h.valid _ hz).2.2.2.2.2.1
  obtain ⟨t, y, save, trace, rfl⟩ := h.visits _ hz
  obtain ⟨a, v, pre, post, ticks, ha, it, value, rest⟩ := trace.row i
  refine ⟨a, v, 2 + pre, post, (congrArg (2 + ·) ticks).trans (Nat.add_assoc ..).symm,
    ?_, ?_, value, rest⟩
  · rw [run_add, show run H 2 s = PMF.pure t from save.span.run, PMF.pure_bind]
    exact ha
  · change y.value.length = k at len
    rw [← len]
    exact it

/-- Execute at an arbitrary location in an enclosing host. The count is
data in register 125. Neither the table nor scratch is initialized here. -/
theorem execute (ready : Decode.Start f p out d r s (svpBits Q))
    (high : 258 ≤ base) (room : base+k*r ≤ p) (positive : 0 < k)
    (count : s.mem 125 = (k : ℤ)) (ptr : s.mem 126 = (base : ℤ))
    (pl : Guest.Placed H s.pc (Dyn.program s.pc S))
    (bounded : EveryExecution S (svpBits Q) (b+1) b b (fun _ => True)) :
    ∃ μ, Execution H S f p out d base b k s Q μ := by
  unfold Dyn.program at pl
  obtain ⟨t, pre, st⟩ := SVPBoost.save_visit ready (Address.placed_left pl)
  have site : Guest.Placed H (s.pc+2) (Dyn.body (s.pc+2) S) := Address.placed_right pl
  let D := { Dyn.driver H S (s.pc+2) f p out d r k (svpBits Q) b with
    returned := fun _ a v => Iteration H S (s.pc+2) f p out d r b (svpBits Q)
      ((a.mem 125).toNat - 1) (a.mem 126).toNat a v }
  let xs := List.replicate k ()
  have len : xs.length = k := List.length_replicate
  have keep (i : ℕ) (hi : 15 < i) : t.mem i = s.mem i := pre.frame i (by simp; omega)
  have left := (keep _ (by decide : 15 < 125)).trans count
  have first := (keep _ (by decide : 15 < 126)).trans ptr
  have init : D.ready xs t := by
    change Dyn.Cursor _ _ _ _ _ _ _ _ _ xs.length t
    rw [len]
    refine ⟨st, ?_, left, le_rfl, base, first, high, room⟩
    rw [Dyn.head, ite_eq_right positive.ne']
    exact pre.pc
  obtain ⟨ν, loop⟩ := Traverse.walk (D := D) (step site bounded f p out d r k) init
  have full : Segment H s (Dyn.ticks r (svpBits Q).length b k) (ν.map (Exit.after 2)) := by
    have seg := loop.segment.prepend (show run H 2 s = PMF.pure t from pre.span.run)
    rw [len] at seg
    exact seg
  have records (z : Exit (Tape r)) (hz : z ∈ ν.support) :
      Loop H S (s.pc+2) f p out d r b (svpBits Q) base t z :=
    loop_of_path (D := D) (fun _ _ _ a => a) (loop.valid z hz) (by rw [len]; exact left) first
  refine ⟨_, ⟨full, ?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    change ν.map Exit.value = _
    exact loop.law.trans (Dyn.tape_law S Q b k)
  · intro y hy
    have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s y.state ready.well
      (full.physical y hy)
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have path := loop.valid z hz
    have finish := path.at_end init
    change Dyn.Cursor (s.pc+2) (Dyn.stop (s.pc+2) S) f p out d r k (svpBits Q) 0 z.state at finish
    obtain ⟨table, last, prior⟩ := Dyn.rows (D := D) (fun _ _ _ h => h.wrote) path high first
    have same := path.bound.1.trans len
    rw [len] at last
    have save : t.time ≤ s.time + SVPBoost.blockPrice f (s.pc+2)*2 := by
      rw [SVPBoost.blockPrice_eq]
      exact pre.span.time
    have cost := (records z hz).time.trans (Nat.add_le_add_left
      (loop_le f p (s.pc+2) S.length (svpBits Q).length b z.value same.le) t.time)
    rw [same] at cost
    refine ⟨?_, finish.start, finish.count, last, table, same, ?_, ?_, peak⟩
    · change z.state.pc = _
      rw [finish.here, Dyn.head, ite_eq_left rfl, Dyn.stop, Dyn.length]
      omega
    · exact fun a lo hi => (prior a lo hi).trans (keep a (by omega))
    · exact (cost.trans (Nat.add_le_add_right save _)).trans_eq (Nat.add_assoc ..)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨t, z, pre, records z hz, rfl⟩

#print axioms Loop
#print axioms Loop.time
#print axioms Loop.reached
#print axioms Loop.row
#print axioms step
#print axioms loop_of_path
#print axioms Execution
#print axioms Execution.time
#print axioms Execution.row
#print axioms execute

end CVPRelease.BatchCharge
