import ExactCVP.ReleaseFreshPadding

/-!
# Direct destination, journal write and positive padding

After an instruction has supplied its value in cell 224, the remaining
execution is deterministic. The following contract works at any absolute
PC, for any positive length of padding.
-/

noncomputable section
namespace CVPRelease.Fresh

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib.Compose

variable {H : Program} {s t : State} {m g : Memory} {xs : List ℕ}
  {F d n : ℕ} {v : ℤ}

/-- All possible targets of the suffix, including both indirect stores. -/
def suffixWrites (F j d : ℕ) : Finset ℕ :=
  {223} ∪ (Log.writes F j d ∪ {239})

/-- The final memory keeps the destination, value and writer scratch cells.
The input memory already contains the new value in register 224. -/
def suffixMem (F : ℕ) (xs : List ℕ) (m : Memory) (d : ℕ) (v : ℤ) : Memory :=
  (Address.writerMem F xs (m.update 223 (data F d)) d v).update 239 0

/-- The number of padding instructions is independent of the word written. -/
def suffixCost (F j d : ℕ) (v : ℤ) (n : ℕ) : ℕ :=
  Address.directCost F d + Log.charge F j d v + 9 * n

structure SuffixRun (H : Program) (s : State) (F : ℕ) (xs : List ℕ)
    (d : ℕ) (v : ℤ) (n : ℕ) (t : State) : Prop where
  run_eq : run H (8 + n) s = PMF.pure t
  pc : t.pc = s.pc + (8 + n)
  live : t.halted = false
  mem : t.mem = suffixMem F xs s.mem d v
  time : t.time = s.time + suffixCost F xs.length d v n
  writes : WritePrefix H s (8 + n) (suffixWrites F xs.length d)

/-- Split the actual code at the two handoffs. The writer uses the pointer
just computed at the first handoff, even when the guest value is zero. -/
theorem suffix_exec
    (pl : Placed H s.pc (Compile.dest d ++ logWrite ++ List.replicate (n+1) Compile.nop))
    (live : s.halted = false) (high : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (value : s.mem 224 = v) :
    ∃ t, SuffixRun H s F xs d v (n+1) t := by
  have body := Compile.placed_left pl
  have dest := Address.directDest_returns (i := d) (Compile.placed_left body) regs.1
  obtain ⟨u, path, pc, running, mem, clock, writes⟩ := dest.exec s rfl rfl live
  have code : Placed H u.pc logWrite := by rw [pc]; exact Compile.placed_right body
  have writer := Log.logWrite_exec (xs := xs) (a := d) code running mem high
    (dest.regs regs) (by simp) ((dest.outside 224 (by simp)).trans value)
  let w := Log.finalState F xs u d v
  have pw : w.pc = s.pc + 8 := by rw [show w.pc = u.pc + 6 from writer.pc, pc]
  have pad : Placed H w.pc (List.replicate (n+1) Compile.nop) := by
    rw [pw]
    exact Compile.placed_right pl
  refine ⟨padState w (n+1), ?_, ?_, pad_live writer.live _, ?_, ?_, ?_⟩
  · rw [show 8 + (n+1) = 2 + (6 + (n+1)) by omega, run_add, path, PMF.pure_bind,
      writer.continue_run]
    exact pad_run pad writer.live _ le_rfl
  · rw [pad_pc, pw, Nat.add_assoc]
  · rw [pad_mem, show w.mem = _ from writer.mem]
    rfl
  · rw [pad_time, show w.time = _ from writer.time, clock, suffixCost]
    omega
  · have pre := writer.continue_prefix (pad_prefix pad writer.live)
    rw [show 8 + (n+1) = 2 + (6 + (n+1)) by omega]
    exact writePrefix_append path (writePrefix_mono writes Finset.subset_union_left)
      (writePrefix_mono pre Finset.subset_union_right)

theorem suffix_image (high : 257 ≤ F) (im : Image F g xs m) (d : ℕ) (v : ℤ) :
    Image F (g.update d v) (xs ++ [d]) (suffixMem F xs m d v) := by
  have dest := Heap.image_update_low im (show 223 < F by omega) (data F d)
  exact Heap.image_update_low (Address.writer_image high dest d v) (by omega) 0

theorem suffix_regs (high : 257 ≤ F) (regs : Regs F xs.length m) (d : ℕ) (v : ℤ) :
    Regs F (xs ++ [d]).length (suffixMem F xs m d v) := by
  have dest : Regs F xs.length (m.update 223 (data F d)) := by
    simpa [Regs, Finsupp.update_apply] using regs
  simpa [suffixMem, Regs, Finsupp.update_apply] using Address.writer_regs high dest d v

theorem suffix_frame {u : Memory} {j : ℕ}
    (outside : SameOutside (suffixWrites F j d) m u) : Frame F m u := by
  intro i hi caller
  apply outside
  simp only [suffixWrites, Log.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, data, slot]
  omega

/-- Exact price difference caused by storing a one instead of a zero. -/
theorem suffixCost_bit (F j d n : ℕ) :
    suffixCost F j d 1 n = suffixCost F j d 0 n + 1 := by
  rw [suffixCost, suffixCost, Log.charge_eq, Log.charge_eq,
    show bits 1 = 1 from rfl, show bits 0 = 0 from rfl]
  omega

end CVPRelease.Fresh
