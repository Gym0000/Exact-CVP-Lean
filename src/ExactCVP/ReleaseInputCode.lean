import ReleaseSpec
import ExactCVP.Relay
import CVPBase.Encoding.Input
import RSA.RAM.Lib.Compose.Trace

/-!
# The integer loader on the public RAM

Instruction translation is pointwise. In particular, addresses in jumps are
already absolute when the translation is applied. The two instruction lists
have identical lengths, including for a nonzero entry address.
-/

namespace CVPRelease.Input

open Pilot.Relay

/-- Convert one instruction to the public machine without changing its operands. -/
def raiseInstr : CVPMachine.RAM.Instr → LinftySVP.Algorithm.Instr
  | .const d z => .const d z
  | .add d x y => .add d x y
  | .sub d x y => .sub d x y
  | .mul d x y => .mul d x y
  | .ediv d x y => .ediv d x y
  | .emod d x y => .emod d x y
  | .load d x => .load d x
  | .store x y => .store x y
  | .jmpPos x t => .jmpPos x t
  | .randBit d => .randBit d
  | .halt => .halt

/-- Convert a whole program, keeping the program counter convention. -/
def raiseProgram (p : CVPMachine.RAM.Program) : LinftySVP.Algorithm.Program :=
  p.map raiseInstr

@[simp] theorem lower_raiseInstr (i : CVPMachine.RAM.Instr) :
    lowerInstr (raiseInstr i) = i := by cases i <;> rfl

@[simp] theorem raise_lowerInstr (i : LinftySVP.Algorithm.Instr) :
    raiseInstr (lowerInstr i) = i := by cases i <;> rfl

@[simp] theorem lower_raiseProgram (p : CVPMachine.RAM.Program) :
    lower (raiseProgram p) = p := by
  simp [raiseProgram, lower, List.map_map, Function.comp_def]

@[simp] theorem raise_lower (p : LinftySVP.Algorithm.Program) : raiseProgram (lower p) = p := by
  simp [raiseProgram, lower, List.map_map, Function.comp_def]

@[simp] theorem raiseProgram_length (p : CVPMachine.RAM.Program) :
    (raiseProgram p).length = p.length := List.length_map _

/-- The translated returning fragment with all jumps resolved at the final entry. -/
def code (e : ℕ) : LinftySVP.Algorithm.Program := raiseProgram (CVPBase.IntegerInput.code e)

/-- Public entry at zero. The caller supplies the instructions starting at PC 88. -/
def loader : LinftySVP.Algorithm.Program := code 0

@[simp] theorem code_length (e : ℕ) : (code e).length = 88 := by simp [code]

@[simp] theorem loader_length : loader.length = 88 := code_length 0

@[simp] theorem lower_code (e : ℕ) : lower (code e) = CVPBase.IntegerInput.code e :=
  lower_raiseProgram _

/-- The whole returning image is syntactically deterministic, including
instructions that might be skipped for a particular bit string. -/
theorem code_clean (e : ℕ) : (code e).all oldClean = true := rfl

theorem lower_placement {p q : LinftySVP.Algorithm.Program} {e : ℕ}
    (h : LinftySVP.Algorithm.Structured.At p e q) :
    CVPMachine.Algorithm.Structured.At (lower p) e (lower q) := by
  intro i hi
  rw [lower_length] at hi
  rw [lower_fetch, lower_fetch, h i hi]

theorem placed {p : LinftySVP.Algorithm.Program} {e : ℕ}
    (h : LinftySVP.Algorithm.Structured.At p e (code e)) :
    CVPMachine.Algorithm.Structured.At (lower p) e (CVPBase.IntegerInput.code e) := by
  rw [← lower_code]
  exact lower_placement h

theorem loader_at (rest : LinftySVP.Algorithm.Program) :
    LinftySVP.Algorithm.Structured.At (loader ++ rest) 0 loader :=
  (LinftySVP.Algorithm.Structured.At.self (loader ++ rest)).left

end CVPRelease.Input

#print axioms CVPRelease.Input.raiseInstr
#print axioms CVPRelease.Input.raiseProgram
#print axioms CVPRelease.Input.code
#print axioms CVPRelease.Input.loader
#print axioms CVPRelease.Input.placed
