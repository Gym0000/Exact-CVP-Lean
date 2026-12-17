import ExactCVP.ReleaseControlTrace

/-!
# The control instructions preserve the journal and pay the original price

The paid guest instruction includes the logical operand and target. The
translated target is separately bounded by the bit length of the physical
return address. The journal contribution to the potential cancels exactly.
-/

namespace CVPRelease.Control
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open Guest Simulation

variable {H G : Program} {base F k : ℕ} {z : Mark} {s t : State} {E : Finset ℕ}

/-- This covers both the taken test and the more expensive fall-through.
There is no bound on the guest target, operand address, or operand value. -/
theorem jumpCost_le (F base a j len : ℕ) (G : Program) (m : Memory) :
    jumpCost F a (location base G j) (m a) ≤
      64 * instructionCost m (.jmpPos a j) + price F base G.length len := by
  have read := Address.readCost_le F a (m a)
  have dst := location_bits_le base G j
  change _ ≤ 64 * (1 + addressBits a + addressBits j + bits (m a)) + _
  unfold jumpCost price
  split <;> omega

theorem haltCost_le (F base n len : ℕ) :
    10 + addressBits (boundary base n) ≤ 64 * 1 + price F base n len := by
  unfold price
  omega

/-- Writes in the scratch registers preserve all three parts of the memory
invariant. The values of those registers at entry are unrestricted. -/
theorem scratch_preserves (h : Inv G base F z s) {u : Memory}
    (fr : SameOutside E s.mem u) (bank : ∀ r ∈ E, 223 ≤ r ∧ r < 240) :
    Frame F s.mem u ∧ Regs F z.journal.length u ∧ Image F z.guest.mem z.journal u := by
  have keep (r : ℕ) (hr : r < 223 ∨ 240 ≤ r) : u r = s.mem r := by
    apply fr
    intro hit
    have := bank r hit
    omega
  refine ⟨fun i _ hi => keep i (by omega), ?_, Heap.image_of_agree h.image ?_⟩
  · unfold Regs
    rw [keep 220 (by decide), keep 221 (by decide), keep 222 (by decide)]
    exact h.regs
  · intro i hi
    exact keep i (by have := h.high; omega)

/-- Even a partial execution preserves the caller, guest image and ABI
registers. The intermediate PC need not be a block boundary. -/
theorem scratch_prefix (h : Inv G base F z s) (pre : WritePrefix H s k E)
    (bank : ∀ r ∈ E, 223 ≤ r ∧ r < 240) {l : ℕ} (hl : l ≤ k)
    (ht : t ∈ (run H l s).support) :
    Frame F s.mem t.mem ∧ Regs F z.journal.length t.mem ∧ Image F z.guest.mem z.journal t.mem :=
  scratch_preserves h (pre.frame l hl t ht) bank

/-- Assemble a one-step span when the guest advances its counters and PC
without changing its memory. This also covers a guest halt. -/
theorem control_span {guestPC guestCost hostCost : ℕ} {stopped : Bool}
    (h : Inv G base F z s) (live : t.halted = false)
    (pc : t.pc = if stopped then boundary base G.length else location base G guestPC)
    (fr : SameOutside E s.mem t.mem) (bank : ∀ r ∈ E, 223 ≤ r ∧ r < 240)
    (time : t.time = s.time + hostCost)
    (paid : hostCost ≤ 64 * guestCost + price F base G.length (z.journal.length + 1)) :
    Span G base F z s 1
      ⟨⟨z.guest.advance guestCost guestPC z.guest.mem stopped, z.journal⟩, t, k⟩ := by
  obtain ⟨frame, regs, im⟩ := scratch_preserves h fr bank
  refine ⟨⟨h.high, live, pc, regs, im⟩, frame, Nat.le_succ _, ?_⟩
  change t.time + logBits F z.journal + 64 * z.guest.time ≤
    s.time + logBits F z.journal + 64 * (z.guest.time + guestCost) +
      1 * price F base G.length (z.journal.length + 1)
  rw [time, Nat.mul_add, Nat.one_mul]
  omega

end CVPRelease.Control
