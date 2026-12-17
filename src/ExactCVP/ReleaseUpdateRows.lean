import ExactCVP.ReleaseCommitFlag

/-!
# Both multiplicative stages for one actual greedy response

The middle point of the iteration need not be size reduced. Its change
and all raw pivot inputs are bounded from the original wire, independently
of the contents of earlier replies.
-/
namespace CVPRelease.UpdateRows
open LinftySVP.Algorithm (State Program bits)
open FlagLayout (Bases)
open FlagBank (Current Before)
open FlagImage (Local)
open GramRebase (current pivotBlock multiply stageWidth rawWidth cacheWidth)
open Greedy (replay changes Tapes)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open InputBounds (W)
open Edge (FitsTable)
open GramRAM (Small)
open scoped Matrix

variable {m n L : ℕ} {A : Basis m n} (t : Fin m → ℚ) (x : Tapes n) (i : Fin n)

def intermediate (A : Basis m n) :=
  multiply (current A t x i.val) (pivotBlock A x i)

def priorChange (A : Basis m n) :=
  (replay A x i.val).change * pivotBlock A x i

def stepChange (A : Basis m n) :=
  GramRebase.pass (Twice.inputDen A t) (intermediate t x i A) (GramScale.rhs A t)

theorem update_basis (full : LinearIndependent ℚ A.col) :
    multiply (intermediate t x i A) (stepChange t x i A) = current A t x (i.val+1) :=
  (GramRebase.iterate t x full i).1.symm

theorem update_change (full : LinearIndependent ℚ A.col) :
    priorChange x i A * stepChange t x i A = (replay A x (i.val+1)).change := by
  have next := (GramRebase.iterate t x full i).2
  simp only [GramRebase.localChange,Tiny.compose_eq] at next
  rw [priorChange,Matrix.mul_assoc]
  exact next.symm

theorem before (full : LinearIndependent ℚ A.col) :
    let B := FlagStep.update (replay A x i.val).basis i (changes A x i)
    let X := intermediate t x i A
    let r := GramScale.rhs A t
    LinearIndependent ℚ B.col ∧
    GramRebase.Represents X r (Twice.inputDen A t) B t ∧
    LinearIndependent ℚ (GramCore.basis X).col ∧
    Small (rawWidth (cvpBits A t).length) X r := by
  intro B X r
  have ind : LinearIndependent ℚ B.col := FlagStep.update_independent _ _ _
    (Greedy.replay_represents A x full i.val).independent (Greedy.changes_unimodular A x i)
  have rep : GramRebase.Represents X r (Twice.inputDen A t) B t :=
    GramRebase.update (GramRebase.at_stage t x full i.val) i (changes A x i)
  exact ⟨ind,rep,rep.independent ind,(GramRebase.raw_small t x full i).2⟩

theorem pass_width (full : LinearIndependent ℚ A.col) :
    FitsTable (W (cvpBits A t).length) (stepChange t x i A) := by
  obtain ⟨ind,rep,_⟩ := before t x i full
  rw [stepChange,GramRebase.pass_eq rep ind]
  intro j k
  have small := ((InputBounds.input full t).step x i).pass j k
  omega

theorem old_width (full : LinearIndependent ℚ A.col) :
    FitsTable (W (cvpBits A t).length) (replay A x i.val).change :=
  ((InputBounds.input full t).state x i.val).changeSize

theorem pivot_width (full : LinearIndependent ℚ A.col) :
    FitsTable (stageWidth (cvpBits A t).length) (priorChange x i A) := by
  have old := old_width t x i full
  have pivot := (GramRebase.raw_small t x full i).1
  have hn := (InputBounds.input full t).cols
  intro j k
  rw [priorChange,Matrix.mul_apply,← GramCore.dot_eq]
  exact (GramRAM.dot_bits (old j) (fun l => pivot l k)).trans
    (Nat.add_le_add_left ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hn) _)

theorem full_cache (full : LinearIndependent ℚ A.col) :
    let X := intermediate t x i A
    let y := GramScale.rhs A t
    let D : ℤ := Twice.inputDen A t
    let C := GramRebase.cache D X y
    Backsolve.MatrixCache C.entries (FlagStep.update (replay A x i.val).basis i (changes A x i)) ∧
    FitsTable (cacheWidth (cvpBits A t).length) C.entries := by
  obtain ⟨ind,rep,_,small⟩ := before t x i full
  have shape := InputBounds.input full t
  exact ⟨(rep.read ind).data,(GramRebase.bounded rep ind small shape.rows shape.cols).1⟩

theorem width_le (L : ℕ) : W L ≤ stageWidth L ∧ stageWidth L ≤ rawWidth L := by
  unfold rawWidth stageWidth
  omega

#print axioms stepChange
#print axioms update_basis
#print axioms update_change
#print axioms pivot_width
#print axioms full_cache
end CVPRelease.UpdateRows
