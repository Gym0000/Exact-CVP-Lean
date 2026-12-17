import ExactCVP.ReleaseFreshText

/-!
# Host execution of constant and coin blocks

The parameter `extra` is the bit charge for a literal in the first
instruction. A coin has no literal charge. Its sampled value still affects
the later indirect store, the returned memory and the peak.
-/

noncomputable section
namespace CVPRelease.Fresh

open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Simulation

variable {H G : Program} {s t : State} {base i F d extra : ℕ} {v : ℤ}
  {xs : List ℕ} {m : Memory}

/-- The RAM transition shared by a literal write and a fixed coin outcome. -/
def writeState (s : State) (d : ℕ) (v : ℤ) (extra : ℕ) : State :=
  s.advance (1 + addressBits d + extra) (s.pc + 1) (s.mem.update d v) false

def bitValue (b : Bool) : ℤ := if b then 1 else 0

/-- The law of the actual RAM instruction, with no conditioning on the bit. -/
theorem coin_run (live : s.halted = false) (fetch : H[s.pc]? = some (.randBit d)) :
    run H 1 s = coin.map (fun b => writeState s d (bitValue b) 0) := by
  rw [run_one]
  simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch]
  rfl

theorem write_regs (regs : Regs F xs.length m) (v : ℤ) :
    Regs F xs.length (m.update 224 v) := by
  simpa [Regs, Finsupp.update_apply] using regs

/-- Split either compiled block immediately after the value instruction. -/
theorem split_block {pc : ℕ} (op : Instr) (d : ℕ)
    (pl : Placed H pc ([op] ++ (Compile.dest d ++ logWrite ++ List.replicate 7 Compile.nop))) :
    H[pc]? = some op ∧
    Placed H (pc + 1) (Compile.dest d ++ logWrite ++ List.replicate 7 Compile.nop) :=
  ⟨pl 0 (by simp), Compile.placed_right pl⟩

/-- The continuation may be entered from either outcome, with arbitrary
previous register contents and arbitrary incoming time and peak. -/
theorem write_suffix
    (pl : Placed H (s.pc + 1) (Compile.dest d ++ logWrite ++ List.replicate 7 Compile.nop))
    (high : 257 ≤ F) (regs : Regs F xs.length s.mem) (v : ℤ) (extra : ℕ) :
    ∃ t, SuffixRun H (writeState s 224 v extra) F xs d v 7 t :=
  suffix_exec (n := 6) pl rfl high (write_regs regs v) (by simp [writeState,
    FasterSVP.RAM.State.advance])

/-- Exact clock at the end of a physical block. -/
theorem SuffixRun.block_time
    (path : SuffixRun H (writeState s 224 v extra) F xs d v 7 t) :
    t.time = s.time + (9 + extra) + suffixCost F xs.length d v 7 :=
  path.time

/-- Both the initial constant instruction and the later store pay for the word. -/
theorem const_exec (pl : Placed H s.pc (Compile.block base G i (.const d v)))
    (live : s.halted = false) (high : 257 ≤ F) (regs : Regs F xs.length s.mem) :
    ∃ t, run H 16 s = PMF.pure t ∧
      SuffixRun H (writeState s 224 v (bits v)) F xs d v 7 t := by
  obtain ⟨head, tail⟩ := split_block (.const 224 v) d pl
  obtain ⟨t, path⟩ := write_suffix (s := s) tail high regs v (bits v)
  refine ⟨t, ?_, path⟩
  rw [show 16 = 1 + (8 + 7) by decide, run_add, run_one, step_const H s _ _ live head,
    PMF.pure_bind]
  exact path.run_eq

/-- The host law is a map of the original fair coin to *states*. Its two
clocks differ by exactly one, because the stored one costs one bit. -/
theorem randBit_exec (pl : Placed H s.pc (Compile.block base G i (.randBit d)))
    (live : s.halted = false) (high : 257 ≤ F) (regs : Regs F xs.length s.mem) :
    ∃ t : Bool → State, run H 16 s = coin.map t ∧
      (∀ b, SuffixRun H (writeState s 224 (bitValue b) 0) F xs d (bitValue b) 7 (t b)) ∧
      (t true).time = (t false).time + 1 := by
  obtain ⟨head, tail⟩ := split_block (.randBit 224) d pl
  choose t path using fun b => write_suffix (s := s) tail high regs (bitValue b) 0
  refine ⟨t, ?_, path, ?_⟩
  · rw [show 16 = 1 + (8 + 7) by decide, run_add, coin_run live head, PMF.bind_map]
    exact Flow.bind_on (fun b _ => (path b).run_eq)
  · rw [(path true).block_time, (path false).block_time, show bitValue true = 1 from rfl,
      show bitValue false = 0 from rfl, suffixCost_bit]
    exact (Nat.add_assoc ..).symm

end CVPRelease.Fresh
