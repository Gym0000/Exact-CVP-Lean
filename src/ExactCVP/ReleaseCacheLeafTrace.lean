import ExactCVP.ReleaseCacheLeafProducer

/-! # Instruction prices and frames on a single stopped path -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory Instr Program State run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)
open LeafPorts (Bases job time)
open LeafBatch (area Row Route Trace)
open CVPRelease.Flow (Exit)

variable {P : Program} {z w u : State} {E F : Finset ℕ} {i j lo mid hi : ℕ}

/-- Join the realized paths, keeping the actual states on both sides of
the shared boundary. In particular the later reads see exactly w.mem. -/
theorem join_trace (head : Route P lo mid E z w i) (tail : Route P mid hi F w u j)
    (left : lo ≤ mid) (right : mid ≤ hi) :
    ∃ states ops, Trace P lo hi (E ∪ F) z u (i+j) states ops ∧ states i = w ∧
      (∀ l ≤ i, SameOutside E z.mem (states l).mem) ∧
      ∀ l, i ≤ l → l ≤ i+j → SameOutside F w.mem (states l).mem := by
  obtain ⟨f, a, h⟩ := head.trace
  obtain ⟨g, b, t⟩ := tail.trace
  let states := fun l => if l < i then f l else g (l-i)
  let ops := fun l => if l < i then a l else b (l-i)
  have before {l : ℕ} (le : l ≤ i) : states l = f l := by
    rcases le.lt_or_eq with lt | rfl
    · exact ite_eq_left lt
    · simp [states, h.finish, t.start]
  have after {l : ℕ} (le : i ≤ l) : states l = g (l-i) := ite_eq_right (by omega)
  have tr : Trace P lo hi (E ∪ F) z u (i+j) states ops := by
    refine ⟨(before (Nat.zero_le _)).trans h.start, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [after (Nat.le_add_right ..), Nat.add_sub_cancel_left, t.finish]
    · intro l hl
      by_cases le : l ≤ i
      · rw [before le]
        exact h.active _ le
      · rw [after (by omega)]
        exact t.active _ (by omega)
    · intro l hl
      by_cases lt : l < i
      · rw [before lt.le]
        exact ⟨(h.inside _ lt).1, (h.inside _ lt).2.trans_le right⟩
      · rw [after (by omega)]
        have loc := t.inside (l-i) (by omega)
        exact ⟨left.trans loc.1, loc.2⟩
    · intro l hl
      by_cases lt : l < i
      · rw [before lt.le, show ops l = a l from ite_eq_left lt]
        exact h.fetched _ lt
      · rw [after (by omega), show ops l = b (l-i) from ite_eq_right lt]
        exact t.fetched _ (by omega)
    · intro l hl x hit
      by_cases lt : l < i
      · rw [before lt.le, show ops l = a l from ite_eq_left lt] at hit
        exact Finset.mem_union_left _ (h.writes _ lt x hit)
      · rw [after (by omega), show ops l = b (l-i) from ite_eq_right lt] at hit
        exact Finset.mem_union_right _ (t.writes _ (by omega) x hit)
    · intro l hl
      by_cases lt : l < i
      · rw [before lt.le, before lt]
        exact h.next _ lt
      · rw [after (by omega), after (by omega), show l+1-i = l-i+1 by omega]
        exact t.next _ (by omega)
    · intro l hl
      by_cases lt : l < i
      · rw [before lt.le, before lt, show ops l = a l from ite_eq_left lt]
        exact h.time _ lt
      · rw [after (by omega), after (by omega), show l+1-i = l-i+1 by omega,
          show ops l = b (l-i) from ite_eq_right lt]
        exact t.time _ (by omega)
    · intro l hl
      by_cases lt : l < i
      · rw [before lt.le, before lt]
        exact h.peak _ lt
      · rw [after (by omega), after (by omega), show l+1-i = l-i+1 by omega]
        exact t.peak _ (by omega)
  refine ⟨states, ops, tr, (before le_rfl).trans h.finish, ?_, ?_⟩
  · intro l le
    rw [before le, ← h.start]
    exact (h.between (Nat.zero_le _) le).2
  · intro l le end'
    rw [after le, ← t.start]
    exact (t.between (Nat.zero_le _) (by omega)).2

variable {d r m c k cap price : ℕ} {q : Request d r m c} {a : Bases}
    {x : Exit (List (Row (15*d+r)))} {W : Window} {t : Text}

/-- The price, peak and every prefix refer to one sequence of fetched
instructions. At and after j all five leaf arrays are protected. -/
def Accounting (q : Request d r m c) (a : Bases) (k : ℕ) (P : Program)
    (z w : State) (j price : ℕ) (E : Finset ℕ) (x : Exit (List (Row (15*d+r)))) : Prop :=
  let F := area (job q a k w.pc) 0 k
  let T := price + time q a k w.pc
  ∃ states ops, Trace P z.pc (w.pc+600) (E ∪ F) z x.state x.ticks states ops ∧
    states j = w ∧
    x.state.time = z.time + ∑ i ∈ Finset.range x.ticks, instructionCost (states i).mem (ops i) ∧
    (∑ i ∈ Finset.range x.ticks, instructionCost (states i).mem (ops i)) ≤ T ∧
    x.state.peak = max z.peak ((Finset.range x.ticks).sup fun i => space (states (i+1)).mem) ∧
    (∀ i ≤ x.ticks, states i ∈ (run P i z).support ∧
      SameOutside (E ∪ F) z.mem (states i).mem ∧
      (states i).time = z.time + ∑ l ∈ Finset.range i, instructionCost (states l).mem (ops l) ∧
      (states i).time ≤ z.time + T ∧ (states i).peak ≤ TapeRAM.baseline z + 2*T ∧
      space (states i).mem ≤ TapeRAM.baseline z + 2*T) ∧
    (∀ i ≤ j, SameOutside E z.mem (states i).mem) ∧
    ∀ i, j ≤ i → i ≤ x.ticks →
      SameOutside F w.mem (states i).mem ∧ LeafPorts.Arrays q a (states i).mem

theorem Result.accounting (res : Result q a k P z w j cap price E x)
    (pre : PickRow.Charged W P t z w j cap price E) (b : LeafPorts.Layout q a)
    (h : LeafPorts.Input q a k w.mem) : Accounting q a k P z w j price E x := by
  obtain ⟨y, rfl, tail⟩ := res.tail
  obtain ⟨states, ops, tr, middle, start, last⟩ :=
    join_trace (Route.charged pre) tail.route (by rw [pre.pc]; exact Nat.le_add_right ..)
      (Nat.le_add_right ..)
  obtain ⟨cost, bound, peak⟩ := tr.fees res.clock
  refine ⟨states, ops, tr, middle, cost, bound, peak, ?_, start, ?_⟩
  · intro i hi
    obtain ⟨visit, frame, meters⟩ := tr.during res.clock hi
    exact ⟨visit, frame, (tr.meters hi).1, meters⟩
  · intro i lo hi
    have frame := last i lo hi
    exact ⟨frame, h.arrays.preserve b frame⟩

/-- Exact shape of the allowed addresses over the complete execution.
This includes the two filled tables and just one reused tape and vector. -/
theorem area_iff {s : ShearRAM.Pointers} {v : VarianceRAM.Bases} {l pc : ℕ}
    (b : Layout q a s v) :
    l ∈ writes q a s ∪ area (job q a k pc) 0 k ↔
      (20 ≤ l ∧ l ≤ 256) ∨ (a.rows ≤ l ∧ l < a.rows+c*(2+2*(15*d+r))) ∨
      (a.qs ≤ l ∧ l < a.qs+2*c) ∨
      (a.free ≤ l ∧ l < a.free + q.reader.count + (15*d+r) + k*(15*d+r)) := by
  rw [Finset.mem_union, LeafPorts.area_iff, writes, Finset.mem_union,
    ShearRAM.batchWrites, ShearRAM.mem_footprint, LeafPorts.cacheWrites,
    Finset.mem_union, Finset.mem_singleton, VarianceRAM.mem_writes, b.rows, ShearRAM.rowLen]
  omega

#print axioms join_trace
#print axioms Result.accounting
#print axioms area_iff

end CVPRelease.CacheLeaf
