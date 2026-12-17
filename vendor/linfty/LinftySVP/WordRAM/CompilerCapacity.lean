module

public import LinftySVP.WordRAM.CompilerState
@[expose] public section


/-! # Source prefix bounds and the compiler's physical arena

An address bound is a bound on the actual source address, including addresses
decoded by indirect instructions. No bound on sparse support cardinality is
used. Source conditions below contain no target execution or simulation law.
-/

noncomputable section

namespace LinftySVP.WordRAM

namespace Source

end Source

namespace Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

/-- Conditions on precisely the source addresses and operands consumed by one
opcode. Indirect pointers are bounded after `Int.toNat`, including negatives. -/
def InstructionBounds (cells L : ℕ) (source : Algorithm.Memory) : SourceInstr → Prop
  | .const d z => d < cells ∧ Algorithm.bits z ≤ L
  | .add d a b | .sub d a b | .mul d a b | .ediv d a b | .emod d a b =>
      d < cells ∧ a < cells ∧ b < cells ∧
        Algorithm.bits (source a) ≤ L ∧ Algorithm.bits (source b) ≤ L
  | .load d a => d < cells ∧ a < cells ∧ (source a).toNat < cells ∧
      Algorithm.bits (source a) ≤ L
  | .store a v => a < cells ∧ v < cells ∧ (source a).toNat < cells ∧
      Algorithm.bits (source a) ≤ L
  | .jmpPos a _ => a < cells
  | .randBit d => d < cells
  | .halt => True

-- Reducing the fixed list of 545 real register-clear instructions needs depth.
end Compiler
end LinftySVP.WordRAM
