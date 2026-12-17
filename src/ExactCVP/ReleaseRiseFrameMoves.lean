import ExactCVP.ReleaseRiseFrameCode

/-! # The four direct instructions at each end of the emission -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

open LinftySVP.Algorithm (instructionCost)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

def publishWrites : Finset ℕ := {20,159,164}
def captureWrites : Finset ℕ := {20,164,167,168}
def entryWrites (F : ℕ) := Spill.writes .save free F fields ∪ publishWrites
def exitWrites := captureWrites ∪ Spill.writes .restore link 0 fields

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

theorem mem_entry : j ∈ entryWrites F ↔
    j = 20 ∨ j = 159 ∨ j = 164 ∨ F ≤ j ∧ j < F+9 := by
  rw [entryWrites,Finset.mem_union,Spill.mem_save,fields_length]
  simp [Spill.scratch,free,publishWrites]
  tauto

theorem mem_exit : j ∈ exitWrites ↔
    j = 20 ∨ (160 ≤ j ∧ j ≤ 168) ∨ j = 205 ∨ j = 217 ∨ j = 218 := by
  simp [exitWrites,captureWrites,Spill.writes,Spill.registers,fields,Spill.scratch,link]
  omega

theorem publish_checked (room : 258 ≤ W.hi) (fit : bits (m 164) ≤ (W.env 0).width) :
    Spill.Checked W publish m (evalBlock publish m) publishWrites := by
  have nine : bits 9 ≤ (W.env 0).width :=
    address_word (show 9 ≤ W.hi by omega)
  constructor
  · simp [publish,free,link,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,fit,nine]
    omega
  · simp [publish,free,link,writesIn,lower,writeAddress,publishWrites]
  · rfl

theorem publish_result (ptr : m 164 = (F : ℤ)) :
    evalBlock publish m 159 = (F : ℤ) ∧ evalBlock publish m 164 = ((F+9 : ℕ) : ℤ) := by
  simp [publish,free,link,evalBlock,lower,eval,Finsupp.update_apply,ptr]

/-- A direct evaluation of both additions on the actual memories. -/
theorem publish_cost (ptr : m 164 = (F : ℤ)) :
    Clear.blockCharge publish m = 64 + 2 * addressBits F := by
  simp [publish,free,link,Clear.blockCharge,lower,instruction,eval,
    instructionCost,FasterSVP.RAM.Instr.cost,Finsupp.update_apply,ptr]
  change 6 + (22 + addressBits F + (10 + (22 + addressBits F + 4))) = _
  omega

/-- Only these three words are read out of the worker return. -/
def outputWidth (b : Memory) := max (bits (b 113)) (max (bits (b 218)) (bits (b 41)))
def copyCost (b : Memory) := 69 + bits (b 113) + bits (b 218) + bits (b 41)

theorem capture_checked (room : 258 ≤ W.hi) (fit : outputWidth b ≤ W.width) :
    Spill.Checked W capture b (evalBlock capture b) captureWrites := by
  unfold outputWidth at fit
  have g := data_word (w := W) (show bits (b 113) ≤ W.width by omega)
  have r := data_word (w := W) (show bits (b 218) ≤ W.width by omega)
  have c := data_word (w := W) (show bits (b 41) ≤ W.width by omega)
  constructor
  · simp [capture,Transfers.ops,Transfers.op,outputs,free,safeBlock,safeOp,lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,g,r,c]
    omega
  · simp [capture,Transfers.ops,Transfers.op,outputs,free,writesIn,lower,writeAddress,captureWrites]
  · rfl

structure Copied (b u : Memory) : Prop where
  frontier : u 164 = b 113
  rows : u 167 = b 218
  count : u 168 = b 41
  frame : SameOutside captureWrites b u

theorem capture_result (c : Spill.Checked W capture b u captureWrites) : Copied b u := by
  refine ⟨?_,?_,?_,c.frame⟩ <;> rw [← c.out] <;>
    simp [capture,Transfers.ops,Transfers.op,outputs,free,evalBlock,lower,eval,Finsupp.update_apply]

theorem capture_cost (b : Memory) : Clear.blockCharge capture b = copyCost b := by
  simp [capture,Transfers.ops,Transfers.op,outputs,free,Clear.blockCharge,lower,instruction,eval,
    instructionCost,FasterSVP.RAM.Instr.cost,Finsupp.update_apply]
  change 6 + (21 + bits (b 113) + (22 + bits (b 218) + (20 + bits (b 41)))) = _
  unfold copyCost
  omega

theorem copyCost_le (fit : outputWidth b ≤ w) : copyCost b ≤ 69 + 3*w := by
  unfold outputWidth at fit
  unfold copyCost
  omega

#print axioms publish_checked
#print axioms publish_cost
#print axioms capture_checked
#print axioms capture_result
#print axioms capture_cost

end CVPRelease.RiseFrame
