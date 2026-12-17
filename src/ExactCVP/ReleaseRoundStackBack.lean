import ExactCVP.ReleaseRoundStackWorker

/-! # Recover the caller at a placed pop and publish the new frontier -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (State Program Memory WellFormed)
open RoundImage (Core Body Begin Back)
open TurnStack (Paid Pushed Popped Resumed popOps popWrites)
open Spec (Coeff)
open TurnTable (Request)

variable {m n : ℕ}

/-- The caller's full contract, together with the physical stack result.
In particular 212 agrees with 225 even before the common scorer. -/
structure Restored (r : Core m n) (dest F inc : ℕ) (s : State) (y : Coeff n) (t : State) : Prop
    extends Back r dest F inc s y t where
  stack : Resumed F bank s.mem y t.mem

variable {r : Core m n} {P : Program} {body : Body} {F inc dest d : ℕ}
    {s a z t : State} {rs : List Request} {x : Option (Coeff n)} {y : Coeff n}

theorem restored (saved : Pushed F bank s.mem a.mem)
    (out : Output body a (F+38) (F+inc) r.width y z)
    (pop : Popped bank s.mem z.mem t.mem) (pc : t.pc = dest)
    (live : t.halted = false) (well : WellFormed t) : Restored r dest F inc s y t := by
  have frame := saved.keep out.toProtected
  have stack := pop.result valid frame out.returned.row
  have reg (i : ℕ) (hi : i ∈ bank.map Fin.val) : t.mem i = s.mem i := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact pop.bank j hj
  have keep : RoundImage.Old F s.mem t.mem :=
    ⟨fun i hi => reg i ((mem_bank i).mpr (.inl hi)), stack.prior, pop.parent⟩
  obtain ⟨ptr, front, same⟩ := pop.outputs valid
  obtain ⟨p, G, atRow, atEnd, low, limit, clean, row⟩ := out.data
  refine ⟨⟨pc, live, well, keep, reg 150 (by decide), reg 151 (by decide), reg 169 (by decide),
    reg 170 (by decide), reg 171 (by decide), p, G, ptr.trans atRow, front.trans atEnd,
    by omega, limit, ?_, row.keep le_rfl le_rfl (fun i hi _ => same i (by omega))⟩, stack⟩
  have := saved.high
  exact fun i hi => (same _ (by omega)).trans (clean i hi)

/-- The first free cell is still above the entire frame, with all remaining
requests covered. The same witness gives the row's score width and cache. -/
theorem Restored.next (h : Restored r dest F inc s y t) (prev : Begin r rs d F inc x s) :
    ∃ p G : ℕ, t.mem 217 = (p : ℤ) ∧ t.mem 225 = (G : ℤ) ∧ TurnStack.Entry G t.mem ∧
      F+38 ≤ G ∧ G ≤ F+inc ∧ G+r.charge rs ≤ r.top ∧
      GroupWinner.Resident G r.width t.mem (p,y) ∧
      TurnWinner.Invariant G r.width r.B r.t x t.mem := by
  obtain ⟨p, G, atRow, free, low, limit, clean, row⟩ := h.data
  obtain ⟨_, T, _, stop, _, far, _⟩ := h.stack.allocated.pointer
  have eq : T = G := Int.natCast_inj.mp (stop.symm.trans free)
  subst T
  have high : 265 ≤ p := row.high
  have last : p+n ≤ G := row.finish
  have cap := prev.capacity
  exact ⟨p, G, atRow, free, ⟨by omega, h.stack.cursor.trans free, clean⟩,
    far, limit, by omega, row, prev.prev.keep low le_rfl h.hold.high h.tag h.best h.val⟩

theorem leave (entry : Begin r rs d F inc x s) (start : Start P r body (slot s.pc) F inc a)
    (saved : Pushed F bank s.mem a.mem)
    (last : Guest.Placed P (a.pc + (body a.pc).length) popCode)
    (out : Output body a (F+38) (F+inc) r.width y z) (well : WellFormed z) :
    ∃ t, Paid P (popOps bank) (F+38) (width r) (popWrites bank) z t ∧
      Popped bank s.mem z.mem t.mem ∧ Restored r (s.pc + (wrap body s.pc).length) F inc s y t := by
  have frame := saved.keep out.toProtected
  obtain ⟨t, paid, pop⟩ := TurnStack.pop_placed_bound valid frame (bank_width start.base entry)
    (out.bound start.capacity).2 out.live (by rw [out.here]; exact last)
  refine ⟨t, paid, pop, restored saved out pop ?_ paid.live (paid.localRun.well well)⟩
  rw [paid.next, TurnStack.pop_length, steps, out.here, start.here, wrap_end, popPC]

theorem side_le (h : F+38 ≤ r.top) :
    TurnStack.cost (F+38) (width r) 119 ≤ side r := by
  change (1 + 3*(F+38).size + (width r+(F+38).size+3)^2)*119 ≤
    (1 + 3*r.top.size + (width r+r.top.size+3)^2)*119
  have le := Nat.size_le_size h
  gcongr

#print axioms restored
#print axioms Restored.next
#print axioms leave
#print axioms side_le

end CVPRelease.RoundStack
