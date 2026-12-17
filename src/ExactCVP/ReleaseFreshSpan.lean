import ExactCVP.ReleaseFreshBlocks

/-!
# One charged write, including its eventual cleanup

There is one new journal occurrence even for a repeated destination or
a zero value. The guest's own instruction charge pays for the unbounded
destination and literal. The fixed simulation price absorbs the base,
register, padding and journal overhead.
-/

namespace CVPRelease.Fresh

open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Simulation

variable {H G : Program} {base F d extra : ℕ} {v : ℤ} {s t : State} {z : Mark}

/-- A literal pays its own width. A sampled bit can add at most one bit to
the cost of the first store. The bound uses the original simulation price. -/
theorem write_budget (F base len : ℕ) (xs : List ℕ) (d : ℕ)
    (width : bits v ≤ extra + 1) :
    9 + extra + suffixCost F xs.length d v 7 + logBits F (xs ++ [d]) ≤
      logBits F xs + 64 * (1 + addressBits d + extra) + price F base len (xs.length + 1) := by
  have dest := Address.directCost_le F d
  have store := Log.charge_le F xs.length d v
  have cleanup := Heap.logBits_snoc_le F xs d
  have count : addressBits xs.length ≤ addressBits (xs.length + 1) :=
    Nat.size_le_size (Nat.le_succ _)
  unfold Log.budget at store
  unfold suffixCost price
  omega

/-- The continuation preserves the caller's frame from before the value
instruction, even when the old value in register 224 was arbitrary. -/
theorem write_frame {xs : List ℕ}
    (path : SuffixRun H (writeState s 224 v extra) F xs d v 7 t)
    (high : 257 ≤ F) (regs : Regs F xs.length s.mem) :
    Frame F s.mem t.mem := by
  intro i hi caller
  apply block_outside path high regs
  simp only [blockWrites, suffixWrites, Log.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, data, slot]
  omega

/-- For a fixed outcome the two counters advance independently, and the
guest and host perform the same logical update at the same destination. -/
theorem write_span (h : Inv G base F z s)
    (next : location base G (z.guest.pc+1) = s.pc+16) (width : bits v ≤ extra + 1)
    (path : SuffixRun H (writeState s 224 v extra) F z.journal d v 7 t) :
    Span G base F z s 1
      ⟨⟨writeState z.guest d v extra, z.journal ++ [d]⟩, t, 16⟩ := by
  refine ⟨⟨h.high, path.live, ?_, ?_, ?_⟩, write_frame path h.high h.regs, ?_, ?_⟩
  · change t.pc = location base G (z.guest.pc + 1)
    rw [next, path.pc]
    rfl
  · change Regs F (z.journal ++ [d]).length t.mem
    rw [path.mem]
    exact suffix_regs h.high (write_regs h.regs v) d v
  · change Image F (z.guest.mem.update d v) (z.journal ++ [d]) t.mem
    rw [path.mem]
    have low : 224 < F := (by decide : 224 < 257).trans_le h.high
    exact suffix_image h.high (Heap.image_update_low h.image low v) d v
  · change (z.journal ++ [d]).length ≤ z.journal.length + 1
    simp
  · change t.time + logBits F (z.journal ++ [d]) + 64 * z.guest.time ≤
      s.time + logBits F z.journal +
        64 * (z.guest.time + (1 + addressBits d + extra)) +
        1 * price F base G.length (z.journal.length + 1)
    rw [path.block_time, Nat.one_mul]
    have budget := write_budget F base G.length z.journal d width
    omega

end CVPRelease.Fresh
