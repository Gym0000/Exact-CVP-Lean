import ExactCVP.ReleaseRoundStackWidth

/-! # Worker inputs after a physical push and the endpoint needed for recovery -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Memory Program State WellFormed bits)
open RoundImage (Core Body Base Begin Old)
open TurnStack (Paid Pushed Popped Protected pushOps popOps pushWrites popWrites)
open TurnTable (Request)
open Spec (Coeff)
open GridRAM (PairAt)

variable {m n : ℕ}

/-- An actual worker entry. No abstract preceding answer, request suffix or
history is an argument. The parent pointer may have either sign. -/
structure Start (P : Program) (r : Core m n) (body : Body) (pc F inc : ℕ) (a : State) : Prop where
  base : Base r
  here : a.pc = pc
  site : Guest.Placed P a.pc (body a.pc)
  live : a.halted = false
  well : WellFormed a
  floor : r.floor ≤ F
  capacity : F + inc ≤ r.top
  entry : TurnStack.Entry (F+38) a.mem
  arrived : ∃ s : State, Paid P (pushOps bank) (F+38) (width r) (pushWrites F bank) s a ∧
    Pushed F bank s.mem a.mem ∧ Old r.floor r.source s.mem

/-- At return only the older high interval and 257 must agree. The row
can reuse existing storage. The allocation limit is inclusive for the
frontier and exclusive for the data, including when the rank is zero. -/
structure Output (body : Body) (a : State) (K limit w : ℕ) (y : Coeff n) (z : State) : Prop
    extends Protected K a.mem z.mem where
  live : z.halted = false
  here : z.pc = a.pc + (body a.pc).length
  data : ∃ p G : ℕ, z.mem 217 = (p : ℤ) ∧ z.mem 225 = (G : ℤ) ∧ K ≤ G ∧ G ≤ limit ∧
    Guest.Clean G z.mem ∧ GroupWinner.Resident G w z.mem (p,y)

variable {P : Program} {r : Core m n} {body : Body} {pc F inc d i K L w : ℕ}
    {s a z : State} {u v : Memory} {rs : List Request} {x : Option (Coeff n)} {y : Coeff n}

/-- The six current argument words pass through the push without being spilled. -/
theorem raw (h : Pushed F bank u v) (lo : 152 ≤ i) (hi : i ≤ 157) : v i = u i := by
  have := h.high
  exact h.frame _ (by rw [TurnStack.mem_push, TurnStack.mem_control]; omega)

theorem pair {q : Grid.Width} (h : Pushed F bank u v)
    (lo : 152 ≤ i) (hi : i ≤ 156) (arg : PairAt u i q) : PairAt v i q :=
  ⟨(raw h lo (by omega)).trans arg.1, (raw h (by omega) (by omega)).trans arg.2⟩

theorem Start.fixed (h : Start P r body pc F inc a) (i : ℕ) (hi : RoundImage.fixed i) :
    a.mem i = r.source i := by
  obtain ⟨_, _, saved, old⟩ := h.arrived
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem_bank i).mpr (.inl hi))
  exact (saved.bank valid hj).trans (old.regs _ hi)

theorem Start.high (h : Start P r body pc F inc a) (i : ℕ) (lo : 265 ≤ i) (hi : i < r.floor) :
    a.mem i = r.source i := by
  obtain ⟨_, _, saved, old⟩ := h.arrived
  exact (saved.prior i lo (hi.trans_le h.floor)).trans (old.high i lo hi)

theorem Start.snapshot (h : Start P r body pc F inc a) :
    a.mem 257 = (F : ℤ) ∧ a.mem F = r.source 257 ∧
    ∀ j (hj : j < bank.length), a.mem (F+1+j) = a.mem bank[j].val := by
  obtain ⟨_, _, saved, old⟩ := h.arrived
  exact ⟨saved.anchor, saved.parent.trans old.link, fun j hj =>
    (saved.words j hj).trans (saved.bank valid (List.getElem_mem hj)).symm⟩

/-- An explicit worker allowance is additive above the 38-word frame. -/
theorem Start.room (h : Start P r body pc F inc a) {extra : ℕ} (fits : 38+extra ≤ inc) :
    F+38+extra ≤ r.top := by
  have := h.capacity
  omega

theorem Output.enlarge (h : Output body a K L w y z) {L' : ℕ} (le : L ≤ L') :
    Output body a K L' w y z := by
  obtain ⟨p, G, ptr, free, lo, hi, clean, row⟩ := h.data
  exact ⟨h.toProtected, h.live, h.here, p, G, ptr, free, lo, hi.trans le, clean, row⟩

theorem Output.budget {extra : ℕ} (h : Output body a (F+38) (F+38+extra) w y z)
    (fits : 38+extra ≤ inc) : Output body a (F+38) (F+inc) w y z :=
  h.enlarge (by omega)

theorem Output.returned (h : Output body a K L w y z) :
    TurnStack.Returned K a.mem y z.mem := by
  obtain ⟨p, G, ptr, free, lo, _, clean, row⟩ := h.data
  exact ⟨h.toProtected, ⟨p, G, ptr, free, (by decide : 258 ≤ 265).trans row.high, lo,
    row.finish, row.data, clean⟩⟩

theorem Output.bound (h : Output body a K L w y z) (limit : L ≤ r.top) :
    K ≤ r.top ∧ bits (z.mem 225) ≤ width r := by
  obtain ⟨_, G, _, free, lo, hi, _⟩ := h.data
  rw [free]
  exact ⟨lo.trans (hi.trans limit), (Nat.size_le_size (hi.trans limit)).trans (address_le r)⟩

/-- Execute the installed prefix and expose the worker and suffix at the PCs
determined by the prefix run. There is no uniform-length assumption on body. -/
theorem enter (base : Base r) (h : Begin r rs d F inc x s)
    (here : Guest.Placed P s.pc (wrap body s.pc)) :
    ∃ a, Paid P (pushOps bank) (F+38) (width r) (pushWrites F bank) s a ∧
      Pushed F bank s.mem a.mem ∧ Start P r body (slot s.pc) F inc a ∧
      Guest.Placed P (a.pc + (body a.pc).length) popCode := by
  have loc := split here
  obtain ⟨_, checked, saved⟩ := TurnStack.push_checked
    (W := TurnStack.win (F+38) (width r)) valid (base.floor.trans h.floor)
      h.ptr le_rfl (bank_width base h)
  obtain ⟨a, paid, eq⟩ := TurnStack.placed checked h.live loc.save
  have pushed : Pushed F bank s.mem a.mem := eq.symm ▸ saved
  have addr : a.pc = slot s.pc := by rw [paid.next, TurnStack.push_length, steps]; rfl
  refine ⟨a, paid, pushed, ⟨base, addr, ?_, paid.live, paid.localRun.well h.well,
    h.floor, Nat.le_of_add_right_le h.capacity, pushed.entry h.clean,
    s, paid, pushed, h.tail.old⟩, ?_⟩
  · rw [addr]; exact loc.worker
  · rw [addr]; exact loc.restore

#print axioms raw
#print axioms pair
#print axioms Start.fixed
#print axioms Start.high
#print axioms Start.snapshot
#print axioms Output.budget
#print axioms Output.returned
#print axioms Output.bound
#print axioms enter

end CVPRelease.RoundStack
