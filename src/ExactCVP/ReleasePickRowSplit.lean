import ExactCVP.ReleasePickRowText

/-! Charged reconstruction of the reverse tape pointer from the saved sum. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

variable {m : Memory} {W : Window} {base N src r T : ℕ}

theorem predecessor (pos : 0 < T) (room : 256 < W.hi) (wide : T.size ≤ W.width)
    (saved : m 204 = (T : ℤ)) :
    ∃ u, Ticket.Path W splitWrites (block predOps) m u 2 [] ∧
      u 20 = ((T-1 : ℕ) : ℤ) := by
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wt : addressBits T ≤ (W.env 0).width := PickTicket.data_nat wide
  have safe : safeBlock W predOps m := by
    simp [predOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, saved]
    omega
  have wr : writesIn splitWrites predOps m := by
    simp [predOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block predOps safe wr, ?_⟩
  simp [predOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, saved, Nat.cast_sub pos]

theorem offset (pos : 0 < T) (b : PickTicket.Bounds W base N src r T)
    (count : m 212 = (r : ℤ)) (start : m 213 = (src : ℤ))
    (width : m 21 = (Nat.clog 2 T : ℤ)) :
    ∃ u, Ticket.Path W splitWrites (block splitOps) m u 2 [] ∧
      u 253 = ((src + r * Nat.clog 2 T : ℕ) : ℤ) := by
  have room := b.room
  have lim := b.tapeEnd
  have attempts : addressBits r ≤ (W.env 0).width := PickTicket.data_nat b.countBits
  have wid : addressBits (Nat.clog 2 T) ≤ (W.env 0).width :=
    PickTicket.data_nat ((Setup.size_self _).trans ((PickTicket.clog_le_size pos).trans b.totalBits))
  have ptr := address_word (w := W) (show src ≤ W.hi by omega)
  have mul := address_word (w := W) (show r * Nat.clog 2 T ≤ W.hi by omega)
  have safe : safeBlock W splitOps m := by
    simp at ptr mul
    simp [splitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, count, start, width]
    omega
  have wr : writesIn splitWrites splitOps m := by
    simp [splitOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block splitOps safe wr, ?_⟩
  simp [splitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, start, width]

/-- No indirect loads occur after the picker until the first suffix word.
The multiplier is the original limit even after early success. -/
theorem split_path (pos : 0 < T) (b : PickTicket.Bounds W base N src r T)
    (count : m 212 = (r : ℤ)) (start : m 213 = (src : ℤ)) (saved : m 204 = (T : ℤ)) :
    ∃ u, Ticket.Path W splitWrites splitText m u (splitTicks T) [] ∧
      u 253 = ((src + r * Nat.clog 2 T : ℕ) : ℤ) := by
  obtain ⟨v, f, pred⟩ := predecessor pos b.room b.totalBits saved
  have wide := PickTicket.data_nat (w := W)
    ((Nat.size_le_size (Nat.sub_le T 1)).trans b.totalBits)
  obtain ⟨y, g, width⟩ := PickTicket.size_path b.room wide pred
  rw [PickTicket.size_pred pos] at g width
  have size := Lookup.widenPath g (show Setup.loopWrites ⊆ splitWrites from
    Finset.subset_insert ..)
  have fr := f.frame.trans size.frame
  obtain ⟨z, h, addr⟩ := offset pos b ((fr 212 (by simp)).trans count)
    ((fr 213 (by simp)).trans start) width
  exact ⟨z, f.seq (size.seq h), addr⟩

end CVPRelease.PickRow
