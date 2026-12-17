import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseInputBounds

/-! # Iterating the integer representation without changing the common denominator -/
namespace CVPRelease.GramRebase
open Spec (Basis Coeff cvpBits)
open CVPBase GramCore
open Tiny (Change)
open Greedy (replay changes query winner)
open scoped Matrix

variable {m n : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
    {A : Basis m n} {t : Fin m → ℚ}

def pass (D : ℤ) (X : Data m n) (y : Column m) :=
  Backsolve.change (cache D X y).entries

def localChange (D : ℤ) (X : Data m n) (y : Column m) (U : Change n) :=
  Tiny.compose U (pass D (multiply X U) y)

def advance (D : ℤ) (X : Data m n) (y : Column m) (U : Change n) :=
  multiply (multiply X U) (pass D (multiply X U) y)

/-- Integer rows with a fixed nonzero scale are unique. This lemma
prevents iterating a loose per-pass growth estimate. -/
theorem unique {Z : Data m n} (h : Represents X y D A t) (g : Represents Z y D A t) : X = Z := by
  funext j r
  exact Int.cast_injective (α := ℚ) ((h.entry r j).trans (g.entry r j).symm)

theorem pass_eq (h : Represents X y D A t) (full : LinearIndependent ℚ A.col) :
    pass D X y = (lllReducePass A).2 := Backsolve.change_eq (h.read full).data

theorem update (h : Represents X y D A t) (i : Fin n) (C : Change (n-i.val)) :
    Represents (multiply X (FlagStep.block i C)) y D (FlagStep.update A i C) t := by
  rw [FlagStep.update_coordinates]
  exact h.right _

theorem next (h : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (i : Fin n) (C : Change (n-i.val)) (good : |C.det| = 1) :
    localChange D X y (FlagStep.block i C) = (FlagStep.step A i C).change ∧
    Represents (advance D X y (FlagStep.block i C)) y D (FlagStep.step A i C).basis t := by
  have before := update h i C
  have ind := FlagStep.update_independent A i C full good
  constructor
  · rw [localChange,Tiny.compose_eq,pass_eq before ind,FlagStep.step_change]
  · rw [FlagStep.step_basis, Backsolve.size_eq (before.read ind).data]
    exact before.right _

def current (A : Basis m n) (t : Fin m → ℚ) (x : Greedy.Tapes n) (k : ℕ) :=
  multiply (GramScale.columns A t) (replay A x k).change

def pivotBlock (A : Basis m n) (x : Greedy.Tapes n) (i : Fin n) :=
  FlagStep.block i (changes A x i)

variable (t) (x : Greedy.Tapes n) (full : LinearIndependent ℚ A.col)

theorem start (A : Basis m n) : current A t x 0 = GramScale.columns A t := by
  rw [current,replay,Tiny.start_eq]
  funext j r
  change dot _ (fun i => (1 : Change n) i j) = _
  simp [dot_eq, Matrix.one_apply]

include full

theorem at_stage (k : ℕ) :
    Represents (current A t x k) (GramScale.rhs A t) (Twice.inputDen A t)
      (replay A x k).basis t :=
  (original A t).stage _ (Greedy.replay_represents A x full k)

theorem request (i : Fin n) :
    let X := current A t x i.val
    let y := GramScale.rhs A t
    let e := scale X y (Twice.inputDen A t) i.val
    let M := projected X y i.val
    0 < e ∧ QueryRAM.Represents M e (query A x i) ∧
      ShortestRAM.Cleared (query A x i) M (e:ℚ) := by
  intro _ _ _ _
  have rep := at_stage t x full i.val
  have ind := (Greedy.replay_represents A x full i.val).independent
  have out := rep.at_cut ind i.isLt.le
  exact ⟨out.1,out.2.1,rep.selection ind i.isLt.le⟩

/-- This holds even if every guest answer is incorrect. Each state is
at once the product with the original basis and the next actual update. -/
theorem iterate (i : Fin n) :
    let X := current A t x i.val
    let y := GramScale.rhs A t
    let D : ℤ := Twice.inputDen A t
    let U := pivotBlock A x i
    current A t x (i.val+1) = advance D X y U ∧
      (replay A x (i.val+1)).change =
        Tiny.compose (replay A x i.val).change (localChange D X y U) := by
  intro X y D U
  obtain ⟨eq,out⟩ := next (at_stage t x full i.val)
    (Greedy.replay_represents A x full i.val).independent i (changes A x i)
    (Greedy.changes_unimodular A x i)
  have rel := at_stage t x full (i.val+1)
  have basis : (replay A x (i.val+1)).basis =
      (FlagStep.step (replay A x i.val).basis i (changes A x i)).basis := by
    rw [Greedy.replay_eq_run,Greedy.replay_eq_run,FlagStep.run_basis A _ i]
  rw [basis] at rel
  refine ⟨unique rel out,?_⟩
  unfold U X y D pivotBlock
  rw [eq,Tiny.compose_eq,Greedy.replay_eq_run,Greedy.replay_eq_run,FlagStep.run_change A _ i]

theorem after_pass :
    let F := cache (Twice.inputDen A t) (current A t x n) (GramScale.rhs A t)
    let B := (replay A x n).basis
    Backsolve.Target F.entries F.target B t ∧
      (List.range (Tiny.leafCount n)).map
        (fun a => Backsolve.solve F.entries F.target (Backsolve.digits n a) n) =
        (Tiny.explore B t (Tiny.table B) n (fun _ => 0)).leaves := by
  intro _ _
  have value := (at_stage t x full n).read (Greedy.replay_represents A x full n).independent
  exact ⟨value,Backsolve.enumeration value⟩

#print axioms advance
#print axioms localChange
#print axioms current
#print axioms request
#print axioms iterate
#print axioms after_pass
end CVPRelease.GramRebase
