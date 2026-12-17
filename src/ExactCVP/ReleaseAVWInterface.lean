module

public import ExactCVP.ReleaseAVWEndStatement

/-! A conditional client of the public statement and a signed-address test.
No proof of Theorem 19 or word-RAM simulation is assumed as a new axiom. -/

public section
namespace CVP.Checks.AVW
open EndStatement

/-- Specialization needed by the high-bit reduction. The implementation
and the independent proof of the hypothesis remain external obligations. -/
theorem forWeightEleven (h : EndStatement.Theorem_19) :
    ∃ (P : List Instr) (b : Nat) (T : Nat → Nat),
      BigO T (3 - ε_T) ∧
      ∀ (n : Nat) (x : ExactTriangle.Instance n),
        (∀ a ∈ ExactTriangle.input x, a.natAbs ≤ n ^ 11) →
        ∀ W ≥ b * (Nat.log2 n + 1), ExactTriangle.SolvedBy x P W (T n) :=
  h 11

/-- A four-bit value of 15 denotes address -1. The unsigned cell 15 must
not be touched even if an unsigned store/load pair would round-trip. -/
def signedAccess : List Instr := [.store 0 1, .load 2 0, .accept]

def checkRun (fuel : Nat) : Bool :=
  match exec signedAccess fuel 0 (loadWords 4 [-1, 5]) with
  | some (true, m) => m (-1) == 5 && m 2 == 5 && m 15 == 0
  | _ => false

theorem signed_and_charged : checkRun 3 = true ∧ checkRun 2 = false := by decide

#print axioms forWeightEleven
#print axioms signed_and_charged

end CVP.Checks.AVW
