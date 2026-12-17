import ExactCVP.ReleaseWindowStepPlaced

/-! # The projected basis and strict progress from the physical successor -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

open RationalChart (columnMap)

/-- Mathematical interpretation of the optional output words. The proper
case also proves positivity, so the division used here is well-defined. -/
def decoded (v : Memory) : Option ℚ :=
  if v 55 = 1 then none else some ((v 56 : ℚ) / v 57)

theorem Result.decode {k : ℕ} {xs : Fin k → ℚ} (r : Result xs s n v) :
    decoded v = Pick.afterCut xs s n (Pick.choose xs s n) (cut xs s n) := by
  unfold decoded
  by_cases ht : cut xs s n < k
  · obtain ⟨eq, _, _, _, val⟩ := r.some ht
    rw [eq, val, r.stop, ite_eq_left ht, ite_eq_right zero_ne_one]
  · have stop : v 55 = 1 := by rw [r.stop, ite_eq_right ht]
    rw [ite_eq_left stop, r.none.mpr stop]

/-- With just the original rank as budget, these are exactly the index,
cut and optional variance of the mathematical projection step. -/
theorem Output.projector (out : Output a h C p (Pick.suffixData (gsLengthSq A) h) s u v) :
    let z := Projector.step (Projector.image A h) s n
    v 50 = (z.index : ℤ) ∧ v 51 = (z.cut.val : ℤ) ∧ decoded v = z.variance := by
  have same : Projector.squares A = gsLengthSq A := funext (Projector.squares_eq A)
  rw [Projector.step_image, same]
  exact ⟨out.chosen.answer.saved.index, out.chosen.answer.saved.lo, out.result.decode⟩

/-- The actual output on the unscaled problem satisfies the geometric
window bound. At a proper cut the returned fraction makes the next
minimizing lower cut strictly positive. -/
theorem Output.geometry (out : Output a h C p (Pick.suffixData (gsLengthSq A) h) s u v)
    (hn : 0 < n) (hs : 0 < s) :
    let xs := Pick.suffixData (gsLengthSq A) h
    let B := Pick.suffix (columnMap A) h
    let i := Pick.choose xs s n
    let r := Real.sqrt s
    let k := cut xs s n
    Pick.WindowSpec B r n i ∧
    v 51 = (Pick.k B (Pick.r r n i) : ℤ) ∧
    v 52 = (Pick.k B (Pick.upper r n i) : ℤ) ∧
    v 53 = (Pick.rankGap B r n i : ℤ) ∧
    (v 55 = 1 ↔ k = n-h) ∧
    ∀ ht : k < n-h, Pick.SuccessorSpec xs B r n i ⟨k, ht⟩ ((v 56 : ℚ) / v 57) := by
  intro xs B i r k
  have hx (j : Fin n) : (gsLengthSq A j : ℝ) = ShortRank.gsSquared (columnMap A) j := by
    rw [← Projector.squares_eq]
    exact Projector.cast_squares _ _
  have gs : ∀ j, (xs j : ℝ) = ShortRank.gsSquared B j :=
    Pick.suffixData_exact (columnMap A) (gsLengthSq A) hx h
  obtain ⟨win, lo, hi, gap⟩ := out.chosen.answer.geometry hn (Nat.sub_le n h) hs B gs
  obtain ⟨_,_,iff,proper⟩ := Pick.choose_step xs s B (Nat.sub_le n h) hn hs gs
  refine ⟨win,lo,hi,gap,out.result.none.symm.trans iff,fun ht => ?_⟩
  obtain ⟨q, val, spec, _⟩ := proper ht
  obtain ⟨eq,_,_,_,read⟩ := out.result.some ht
  have qeq := Option.some.inj (val.symm.trans eq)
  rw [read, ← qeq]
  exact spec

#print axioms Result.decode
#print axioms Output.projector
#print axioms Output.geometry

end CVPRelease.WindowStep
