module

public import RSA.Machine.Primitives.Input
import LinftySVP.Algorithm.SpaceFromTime
import RSA.SpecFacts.Encoding

/-! A fixed RAM image for the three-field calling convention, with a register result
and a common polynomial bound for fuel, bit time and peak sparse space. -/

public section

namespace RSA.Machine.Primitives
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Verify (Std privExpCompute privExpCompute_eq_privExp)

/-- Both arms and every loop body contribute to the syntactic check. -/
@[expose] def coinFree : Stmt → Bool
  | .skip => true
  | .atom (.fairBit _) => false
  | .atom _ => true
  | .seq a b | .ifPos _ a b => coinFree a && coinFree b
  | .whilePos _ body => coinFree body

private def allowed : Instr → Bool
  | .randBit _ => false
  | _ => true

private theorem locations_clean (control : ℕ) (c : Stmt) (pc : ℕ) :
    (locations control c pc).all (fun ev => allowed ev.instruction) = coinFree c := by
  induction c generalizing pc with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb => simp [locations, coinFree, ha, hb]
  | ifPos r a b ha hb =>
    simp only [locations, List.all_append, List.all_cons, List.all_nil, ha, hb, coinFree]
    simp [allowed, Event.instruction, Op.instruction, Bool.and_comm]
  | whilePos r b hb =>
    simp only [locations, List.all_append, List.all_cons, List.all_nil, hb, coinFree]
    simp [allowed, Event.instruction, Op.instruction]

theorem compile_noRandom (control : ℕ) (c : Stmt) (h : coinFree c = true) :
    RSA.Spec.NoRandom (compileWith control c) := by
  change (compileWith control c).all allowed = true
  rw [compileWith, sourceCode, List.map_append, List.all_append]
  change (((locations control c 0).map Event.instruction).all allowed && true) = true
  rw [Bool.and_true, List.all_map]
  exact (locations_clean control c 0).trans h

end RSA.Machine.Primitives
