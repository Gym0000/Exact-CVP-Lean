import ExactCVP.ReleaseDockFamily

/-! # The live interface at the first instruction of Cycle.code -/

namespace CVPRelease.Dock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured

variable {H Z : Program} {s t : State} {src base N w k : ℕ} {A B C : HighBits.Edge N}

/-- The non-oracle arguments to Cycle.physical, at the returned state. -/
theorem Return.handoff (r : Return H s t k src base w A B C)
    (next : Guest.Placed H (s.pc+262) (Cycle.code (s.pc+262) Z)) :
    let x := encode A B C
    let h := height x
    Guest.Placed H t.pc (Cycle.code t.pc Z) ∧ t.halted = false ∧ WellFormed t ∧
    WalkInit.Input t.mem x base (dst base N) (p base N h) (p base N h) (bank base N h) ∧
    VoteEnter.Layout N (padSize N h) base (dst base N) (p base N h) (bank base N h) :=
  ⟨by rw [r.next]; exact next, r.live, r.well, r.result.input, r.result.layout⟩

/-- A caller may place the two images together. The entire charge and
trace here stop before the first instruction of the second image. -/
theorem at_cycle (a : Resident src base w A B C s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc ++ Cycle.code (s.pc+262) Z)) :
    ∃ t k, Return H s t k src base w A B C ∧ Guest.Placed H t.pc (Cycle.code t.pc Z) := by
  obtain ⟨t,k,r⟩ := placed a live (Compile.placed_left here)
  have right := Compile.placed_right here
  rw [code_length] at right
  exact ⟨t,k,r,(r.handoff right).1⟩

/-- The first cycle instruction is present and its target still contains
the caller's value. Register 219 will be initialized by WalkInit itself. -/
theorem Return.unspent (r : Return H s t k src base w A B C)
    (pl : Guest.Placed H t.pc (Cycle.code t.pc Z)) :
    H[t.pc]? = some (.const 243 0) ∧ t.mem 243 = s.mem 243 ∧ t.mem 219 = s.mem 219 := by
  have := r.entry.low
  exact ⟨pl 0 (by rw [Cycle.code_length]; omega),
    r.frame 243 (by rw [mem_writes]; omega), r.frame 219 (by rw [mem_writes]; omega)⟩

theorem placed_between (before body after : Program) :
    Guest.Placed (before ++ body ++ after) before.length body := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

/-- Arbitrary prologue and continuation. The actual next instruction can
also be observed when the continuation is empty. -/
theorem embedded (before after : Program) (pc : s.pc = before.length)
    (a : Resident src base w A B C s.mem) (live : s.halted = false) :
    let H := before ++ code before.length ++ after
    ∃ t k, Return H s t k src base w A B C ∧ H[t.pc]? = after[0]? := by
  intro H
  have here : Guest.Placed H s.pc (code s.pc) := by
    rw [pc]
    exact placed_between before (code before.length) after
  obtain ⟨t,k,r⟩ := placed a live here
  refine ⟨t,k,r,?_⟩
  have loc : t.pc = (before ++ code before.length).length := by
    rw [r.next, pc, List.length_append, code_length]
  rw [loc, List.getElem?_append_right le_rfl, Nat.sub_self]

/-- Two consecutive placements can start from the same signed tables and
the same encoded buffer. The second shift overwrites the first encoding. -/
theorem twice (a : Resident src base w A B C s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc ++ code (s.pc+262))) :
    ∃ y t j k, Return H s y j src base w A B C ∧ Return H y t k src base w A B C ∧
      t.pc = s.pc + 524 ∧ run H (j+k) s = PMF.pure t ∧
      SameOutside (writes base N) s.mem t.mem ∧ BlockABI.SignedAt t.mem src A B C := by
  obtain ⟨y,j,r⟩ := placed a live (Compile.placed_left here)
  have later := Compile.placed_right here
  rw [code_length, ← r.next] at later
  obtain ⟨t,k,q⟩ := placed (a.keep r.frame) r.live later
  exact ⟨y,t,j,k,r,q,by rw [q.next, r.next, Nat.add_assoc],
    (r.resume k).trans q.run_eq, r.frame.trans q.frame, q.result.shifted.source⟩

#print axioms Return.handoff
#print axioms at_cycle
#print axioms Return.unspent
#print axioms embedded
#print axioms twice

end CVPRelease.Dock
