import ExactCVP.ReleaseAluPrepare

/-!
# Exact execution of a placed arithmetic block

The final store is followed by the increment of the journal count and
a real zero write to register 239. The footprint covers every prefix.
-/

namespace CVPRelease.Alu

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib.Compose CVPRelease.Guest

variable {H : Program} {s : State} {F d a b : ℕ} {g m : Memory} {xs : List ℕ} {v : ℤ}

/-- The last instruction changes the memory, clock and possibly the recorded peak. -/
theorem padding_exec (placed : Placed H s.pc [Compile.nop]) (live : s.halted = false) :
    run H 1 s = PMF.pure (constState s 239 0) ∧ WritePrefix H s 1 {239} := by
  have fetch : H[s.pc]? = some (.const 239 0) := placed 0 (by decide)
  refine ⟨by rw [run_one, step_const H s 239 0 live fetch], ?_⟩
  intro k hk u hu _ i found r hit
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  obtain rfl : i = .const 239 0 := Option.some.inj (found.symm.trans fetch)
  exact Finset.mem_singleton.mpr (Option.some.inj hit.symm)

/-- Postcondition for the writer with its padding, independent of the preparation. -/
structure Written (F : ℕ) (g : Memory) (xs : List ℕ) (d : ℕ) (v : ℤ) (u : Memory) : Prop where
  regs : Regs F (xs ++ [d]).length u
  image : Image F (g.update d v) (xs ++ [d]) u
  pad : u 239 = 0

/-- The interval records the actual clock and the complete physical write prefix. -/
structure Execution (H : Program) (s t : State) (ticks charge : ℕ) (E : Finset ℕ) : Prop where
  path : run H ticks s = PMF.pure t
  pc : t.pc = s.pc + ticks
  live : t.halted = false
  time : t.time = s.time + charge
  writes : WritePrefix H s ticks E

theorem Execution.outside {t : State} {k c : ℕ} {E : Finset ℕ} (h : Execution H s t k c E) :
    SameOutside E s.mem t.mem := by
  apply h.writes.frame k le_rfl
  rw [h.path, PMF.mem_support_pure_iff]

/-- The writer takes six instructions and the one-instruction suffix is always executed. -/
theorem write_and_pad (placed : Placed H s.pc (logWrite ++ [Compile.nop]))
    (live : s.halted = false) (hm : s.mem = m) (hf : 257 ≤ F)
    (regs : Regs F xs.length m) (im : Image F g xs m)
    (ptr : m 223 = data F d) (value : m 224 = v) :
    ∃ t, Execution H s t 7 (Log.charge F xs.length d v + 9)
        (Log.writes F xs.length d ∪ {239}) ∧
      t.mem = (Log.finalMemory F xs m d v).update 239 0 ∧ Written F g xs d v t.mem := by
  obtain ⟨writer, pad⟩ := Log.split_placed placed
  have log := Log.logWrite_exec writer live hm hf regs ptr value
  let u := Log.finalState F xs s d v
  have atPad : Placed H u.pc [Compile.nop] := by rw [log.pc]; exact pad
  obtain ⟨last, pre⟩ := padding_exec atPad log.live
  have final : u.mem = Log.finalMemory F xs m d v := log.mem
  have after : Image F (g.update d v) (xs ++ [d]) u.mem := by
    rw [final]
    exact Address.writer_image hf im d v
  refine ⟨constState u 239 0, ⟨?_, ?_, rfl, ?_, log.continue_prefix pre⟩, ?_, ?_, ?_, ?_⟩
  · rw [show 7 = 6 + 1 from rfl, log.continue_run, last]
  · exact (congrArg (· + 1) log.pc)
  · change u.time + 9 = _
    rw [log.time, Nat.add_assoc]
  · exact congrArg (fun y : Memory => y.update 239 0) final
  · have reg : Regs F (xs ++ [d]).length u.mem := by
      simpa only [List.length_append, List.length_singleton] using log.regs
    change Regs _ _ (u.mem.update 239 0)
    simpa [Regs, Finsupp.update_apply] using reg
  · exact Heap.image_update_low after (show 239 < F by omega) 0
  · change (u.mem.update 239 0) 239 = 0
    simp

/-- Includes the two dynamically addressed stores and the padding register. -/
def writes (F n d : ℕ) : Finset ℕ :=
  prepareWrites ∪ (Log.writes F n d ∪ {239})

theorem caller_frame {n : ℕ} {u : Memory} (h : SameOutside (writes F n d) m u) :
    Frame F m u := by
  intro i low caller
  apply h
  simp only [writes, prepareWrites, Log.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, data, slot]
  omega

/-- Exact returned memory, including register contents outside the guest image. -/
noncomputable def output (op : Kind) (F : ℕ) (xs : List ℕ) (m : Memory) (d a b : ℕ)
    (x y : ℤ) : Memory :=
  (Log.finalMemory F xs (prepared op m F d a b x y) d (op.eval x y)).update 239 0

/-- Execute the two reads, arithmetic, address calculation, writer and padding in H.
The PC of the first instruction and both incoming counters are unrestricted. -/
theorem raw_exec (op : Kind)
    (placed : Placed H s.pc (Compile.binary d a b (op.instr 224 226 227) ++ [Compile.nop]))
    (live : s.halted = false) (hf : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (im : Image F g xs s.mem) :
    ∃ t, Execution H s t 16 (op.blockCost F xs.length d a b (g a) (g b))
        (writes F xs.length d) ∧
      t.mem = output op F xs s.mem d a b (g a) (g b) ∧
      Written F g xs d (op.eval (g a) (g b)) t.mem := by
  rw [binary_layout, List.append_assoc] at placed
  obtain ⟨start, rest⟩ := Log.split_placed placed
  have prep := prepare_returns op start hf regs.1 im
  obtain ⟨u, path, pc, lu, mu, time, pre⟩ := prep.exec s rfl rfl live
  have placedRest : Placed H u.pc (logWrite ++ [Compile.nop]) := by rw [pc]; exact rest
  obtain ⟨ptr, value⟩ := prepared_inputs op s.mem F d a b (g a) (g b)
  obtain ⟨t, tail, mem, post⟩ := write_and_pad placedRest lu mu hf
    (prep.regs regs) (prep.image hf im) ptr value
  refine ⟨t, ⟨?_, ?_, tail.live, ?_, ?_⟩, mem, post⟩
  · rw [show 16 = 9 + 7 from rfl, run_add, path, PMF.pure_bind, tail.path]
  · rw [tail.pc, pc]
  · rw [tail.time, time, Kind.blockCost, Nat.add_assoc, Nat.add_assoc]
  · exact writePrefix_append path (writePrefix_mono pre Finset.subset_union_left)
      (writePrefix_mono tail.writes Finset.subset_union_right)

end CVPRelease.Alu
