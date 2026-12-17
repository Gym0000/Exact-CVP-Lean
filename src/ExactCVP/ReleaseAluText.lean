import ExactCVP.ReleaseAluLibrary

/-!
# Library certificate for the exact compiled block

The named instructions below lower to the compiler's emitted list at every
placement. Neither the selected window nor the named instructions depend
on any bound supplied by a caller.
-/

namespace CVPRelease.Alu

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered (block)
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest

namespace Kind

/-- The ALU leaf at offset six. -/
def named (op : Kind) : Named.Op (Fin 256) :=
  let value : Fin 256 := ⟨224, by decide⟩
  let x : Fin 256 := ⟨226, by decide⟩
  let y : Fin 256 := ⟨227, by decide⟩
  match op with
  | .add => .add value x y
  | .sub => .sub value x y
  | .mul => .mul value x y
  | .ediv => .ediv value x y
  | .emod => .emod value x y

/-- The two input addresses and the destination are arbitrary natural numbers.
Only the physical register indices inhabit the fixed bank. -/
def ops (op : Kind) (d a b : ℕ) : Ops :=
  let base : Fin 256 := ⟨220, by decide⟩
  let dst : Fin 256 := ⟨223, by decide⟩
  let tmp : Fin 256 := ⟨225, by decide⟩
  let x : Fin 256 := ⟨226, by decide⟩
  let y : Fin 256 := ⟨227, by decide⟩
  let pad : Fin 256 := ⟨239, by decide⟩
  [.const tmp (↑(2 * a : ℕ)), .add tmp base tmp, .load x tmp,
   .const tmp (↑(2 * b : ℕ)), .add tmp base tmp, .load y tmp,
   op.named, .const dst (↑(2 * d : ℕ)), .add dst base dst] ++
    Address.writerOps ++ [.const pad 0]

def text (op : Kind) (d a b : ℕ) : Text := block (op.ops d a b)

theorem ops_length (op : Kind) (d a b : ℕ) : (op.ops d a b).length = 16 := rfl

theorem ops_deterministic (op : Kind) (d a b : ℕ) :
    ∀ leaf ∈ op.ops d a b, ∀ r, leaf.lower bank 0 ≠ .fairBit r := by
  cases op <;> simp [ops, named, Address.writerOps, Named.Op.lower]

theorem fragment_binary (op : Kind) (d a b pc : ℕ) :
    fragment ctl (lowered (op.text d a b)) pc =
      Compile.binary d a b (op.instr 224 226 227) ++ [Compile.nop] := by
  cases op <;> rfl

/-- Exact instruction identity, also for blocks embedded after a nonempty host prefix. -/
theorem fragment_block (op : Kind) (d a b pc base : ℕ) (G : Program) (i : ℕ) :
    fragment ctl (lowered (op.text d a b)) pc =
      Compile.block base G i (op.instr d a b) := by
  rw [fragment_binary, block_layout]

variable {F : ℕ} {m g : Memory} {xs : List ℕ}

/-- A complete library run with the exact output and sum of instruction charges.
The existential window is available for library composition only. -/
theorem runs (op : Kind) (d a b : ℕ)
    (hf : 257 ≤ F) (regs : Regs F xs.length m) (im : Image F g xs m) :
    ∃ w, safeBlock w (op.ops d a b) m ∧
      Address.blockCharge (op.ops d a b) m = op.blockCost F xs.length d a b (g a) (g b) ∧
      Runs w (op.text d a b) m 16 (writes F xs.length d)
        (fun u => u = output op F xs m d a b (g a) (g b) ∧
          Written F g xs d (op.eval (g a) (g b)) u) := by
  apply certify_block (op.ops_deterministic d a b)
  intro H s hm live placed
  subst m
  change Placed H s.pc (fragment ctl (lowered (op.text d a b)) s.pc) at placed
  rw [fragment_binary] at placed
  exact raw_exec op placed live hf regs im

/-- Execute the certified text at the actual PC of the surrounding program.
The prefix protects the caller even between the data and journal stores. -/
theorem host_run (op : Kind) {H G : Program} {s : State} {d a b base i : ℕ}
    (placed : Placed H s.pc (Compile.block base G i (op.instr d a b)))
    (live : s.halted = false) (hf : 257 ≤ F)
    (regs : Regs F xs.length s.mem) (im : Image F g xs s.mem) :
    ∃ t, Execution H s t 16 (op.blockCost F xs.length d a b (g a) (g b))
        (writes F xs.length d) ∧
      (t.mem = output op F xs s.mem d a b (g a) (g b) ∧
        Written F g xs d (op.eval (g a) (g b)) t.mem) ∧
      SameOutside (writes F xs.length d) s.mem t.mem ∧
      PrefixIn (op.text d a b) s.mem 16 (writes F xs.length d) := by
  obtain ⟨w, safe, cost, cert⟩ := op.runs d a b hf regs im
  rw [← op.fragment_block d a b s.pc base G i] at placed
  exact run_certified safe cost cert live placed

end Kind
end CVPRelease.Alu
