import ExactCVP.ReleaseOrientForkEmpty
import ExactCVP.ReleaseOrientForkClosed

/-! # Boundary fixtures with a nonzero PC and arbitrary old memory -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

namespace Test

/-- Only the twelve raw registers are set. -/
noncomputable def load (r : Request m n) (s : Memory) : Memory :=
  let a := (((s.update 120 m).update 121 n).update 122 r.c.q).update 123 r.c.h
  let b := (((a.update 124 r.u).update 125 r.v).update 126 r.x).update 127 r.y
  (((b.update 128 r.shift).update 129 r.F).update 130 r.matrix).update 131 r.target

theorem regs (r : Request m n) (s : Memory) : Registers r (load r s) := by
  constructor <;> simp [load, Finsupp.update_apply]

theorem outside (r : Request m n) (s : Memory) (j : ℕ) (away : j < 120 ∨ 131 < j) :
    load r s j = s j := by
  simp [load, Finsupp.update_apply, show j ≠ 120 by omega, show j ≠ 121 by omega,
    show j ≠ 122 by omega, show j ≠ 123 by omega, show j ≠ 124 by omega,
    show j ≠ 125 by omega, show j ≠ 126 by omega, show j ≠ 127 by omega,
    show j ≠ 128 by omega, show j ≠ 129 by omega, show j ≠ 130 by omega, show j ≠ 131 by omega]

def host (body : Text) : Program := [.halt] ++ code body 1 ++ [.halt]
def start (s : Memory) : State := ⟨1, s, false, 93, LinftySVP.Algorithm.space s⟩

theorem here (body : Text) : At (host body) 1 (code body 1) := by
  have head : At (host body) 0 (([.halt] : Program) ++ code body 1) := (At.self _).left
  exact head.right

/-- This random arm is deliberately left unspecified on the sparse tests. -/
def coin : Text := .atom (.fairBit r[19])

open ScoreFold.Test (vec basis target)
def xs := [vec (-6), vec 0]
def ys := [vec 0]

/-- Aliasing is intentional. Y is the second X row, and the coefficient
shift is also the cleared matrix. The scalar target is minus one. -/
noncomputable def sample (l r : List (Coeff 1)) : Request 1 1 :=
  ⟨⟨7,3⟩, basis, target, fun _ => true, l, r, 258, 259, 260, 262, 260, 261⟩

noncomputable def data (s : Memory) :=
  (((s.update 258 (-6)).update 259 0).update 260 1).update 261 (-2)

noncomputable def entry (l r : List (Coeff 1)) (s : Memory) := load (sample l r) (data s)

theorem input (s : Memory) {l r : List (Coeff 1)} (left : l = xs ∨ l = []) (right : r = ys ∨ r = []) :
    Raw (sample l r) (entry l r s) := by
  have lay : Layout (sample l r) := by
    rcases left with rfl | rfl <;> rcases right with rfl | rfl <;>
      constructor <;> constructor <;> decide
  refine ⟨by change 0 < 3; decide, lay, regs .., ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases left with rfl | rfl
    · change Fin 2 at i
      fin_cases i <;> fin_cases j <;> rw [entry, outside _ _ _ (by simp [sample])] <;>
        simp [data, Finsupp.update_apply, sample, xs, vec]
    · exact Fin.elim0 i
  · intro i j
    rcases right with rfl | rfl
    · change Fin 1 at i
      fin_cases i
      fin_cases j
      rw [entry, outside _ _ _ (by simp [sample])]
      simp [data, Finsupp.update_apply, sample, ys, vec]
    · exact Fin.elim0 i
  · intro j
    fin_cases j
    rw [entry, outside _ _ _ (by simp [sample])]
    simp [data, Finsupp.update_apply, sample, ActualTags.bitLift]
  · intro i j
    fin_cases i
    fin_cases j
    change load _ _ 260 = ScoreRAM.clearedX basis target 0 0
    rw [outside _ _ _ (by decide), ScoreFold.Test.cleared.1]
    simp [data, Finsupp.update_apply]
  · intro i
    fin_cases i
    change load _ _ 261 = ScoreRAM.clearedV basis target 0
    rw [outside _ _ _ (by decide), ScoreFold.Test.cleared.2]
    simp [data, Finsupp.update_apply]

theorem tail (s : Memory) (l r : List (Coeff 1)) (i : ℕ) (hi : 262 ≤ i) :
    entry l r s i = s i := by
  rw [entry, outside _ _ _ (by omega)]
  simp [data, Finsupp.update_apply, show i ≠ 258 by omega, show i ≠ 259 by omega,
    show i ≠ 260 by omega, show i ≠ 261 by omega]

theorem fit : Width (sample xs ys) 3 := by
  constructor
  · intro x hx j
    simp only [sample, xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> fin_cases j <;> decide
  · intro y hy j
    simp only [sample, ys, List.mem_singleton] at hy
    subst y
    fin_cases j
    decide

/-- Product order gives two distinct coefficients tying for the minimum. -/
theorem table :
    SparsePairs.rows xs.get ys.get (ActualTags.bitLift fun _ => true) = ![vec (-5),vec 1] := by
  funext i j
  change Fin 2 at i
  fin_cases i <;> fin_cases j <;> decide

theorem scores :
    ScoreRAM.scores (ScoreRAM.clearedX basis target) (ScoreRAM.clearedV basis target)
      (SparsePairs.rows xs.get ys.get (ActualTags.bitLift fun _ => true)) = ![9,9] := by
  rw [table]
  funext i
  change Fin 2 at i
  fin_cases i <;> norm_num [ScoreRAM.scores, ScoreRAM.score_key, ScoreFold.Test.key_vec]

#print axioms host
#print axioms coin
#print axioms input
#print axioms table
#print axioms scores

end Test

end CVPRelease.OrientFork

