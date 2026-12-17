module

public import LinftySVP.Algorithm.StructuredLayout
public meta import Mathlib.Tactic.Eval

/-! Quoting a closed vendor text keeps the compiler's register bank and removes
the proof dependencies of the default numerals of type `Fin 256`. Each use
has a separate kernel-checked definitional equality to its source. -/

namespace RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured

@[expose] public def bankReg (i : ℕ) : Fin 256 := ⟨i % 256, Nat.mod_lt _ (by decide)⟩

public meta section
open Lean

-- Check a source register at elaboration; the stored numeral carries its bound.
scoped macro "r[" n:num "]" : term => `((⟨$n, by decide⟩ : Fin 256))

deriving instance ToExpr for Named.Op
deriving instance ToExpr for Named.Stmt

/-- Reify only register indices, constructor tags and integer literals. -/
macro "bankText% " t:term : term =>
  `((eval% (($t).rename Fin.val)).rename bankReg)

end
end RSA.Machine.Primitives
