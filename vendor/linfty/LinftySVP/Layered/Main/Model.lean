module

public import Mathlib.Tactic.IrreducibleDef
public import LinftySVP.Algorithm.Scales
public import LinftySVP.Implementation.ClosureThresholdFormulas
public import LinftySVP.Search.PrefixTableCost
@[expose] public section


/-! The counted, finite experiment of Algorithms 1 and 2. The lists in the
analysis transcript are ghost observations. The machines only return the value
projection. The two deterministic subroutines expose their selected outputs and operation counts. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured FasterSVP.GDD26
open scoped Classical BigOperators

abbrev Text := Named.Stmt (Fin 256)
def bank := Named.Allocation.fin 256
abbrev lowered (t : Text) := t.lower bank 0
abbrev ctl := bank.limit 0

namespace Model
def transferenceFactor (n : ℕ) := n
def reductionFactor (n : ℕ) := 2*(n+1)

def depthTestWith (n transfer reduction j : ℕ) : Prop :=
  (8*n^4*transfer*reduction : ℕ) ≤ (1 + 1/(n : ℚ)^3)*(20/19 : ℚ)^j

theorem depthWith_exists (n transfer reduction : ℕ) : ∃ j, depthTestWith n transfer reduction j := by
  let t := 8*n^4*transfer*reduction
  refine ⟨19*t,?_⟩
  have h := one_add_mul_le_pow (a := (1/19 : ℚ)) (by norm_num) (19*t)
  have v : (t : ℚ) ≤ (20/19 : ℚ)^(19*t) := by
    norm_num at h
    linarith
  exact v.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))

def depthWith (n transfer reduction : ℕ) := Nat.find (depthWith_exists n transfer reduction)
abbrev treeDepth (n : ℕ) := depthWith n (transferenceFactor n) (reductionFactor n)

def wordsQ (q : ℚ) : List ℤ := [q.num,q.den]
open scoped ENNReal

end Model
end LinftySVP.Layered.Main
