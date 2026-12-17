import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseMovesGrid
import ExactCVP.ReleaseMovesBudget
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseForestInput

/-! # Exact field accounting and polynomial envelopes for the movement counters -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {m n w j : ℕ} {A : Basis m n}

/-- Magnitudes only. A signed zero has an empty payload. -/
def magnitude (xs : List ℤ) := xs.foldr (fun z a => Moves.bits z.natAbs + a) 0

theorem magnitude_step (xs : List ℤ) (hj : j < xs.length) :
    magnitude (xs.drop j) = magnitude (xs.drop (j+1)) + bits xs[j] := by
  rw [List.drop_eq_getElem_cons hj, add_comm (magnitude _) (bits _)]
  simp only [magnitude, Moves.bits_eq, List.foldr_cons]
  rfl

theorem drop_le (xs : List ℤ) (j : ℕ) : magnitude (xs.drop j) ≤ magnitude xs := by
  induction xs generalizing j with
  | nil => simp
  | cons z xs ih =>
    cases j with
    | zero => simp
    | succ j => exact (ih j).trans (Nat.le_add_left _ _)

theorem length_eq (xs : List ℤ) :
    (CVPBase.Encoding.encode xs).length = 2 * (magnitude xs + xs.length) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [Wire.encode_length_cons, ih]
    simp only [magnitude, Moves.bits_eq, List.foldr_cons, List.length_cons]
    omega

theorem total_eq (A : Basis m n) :
    magnitude (Spec.basisFields A) = m.size + n.size + magnitude (fields A) := by
  change magnitude ((m:ℤ) :: (n:ℤ) :: fields A) = _
  simp [magnitude, Moves.bits_eq, add_assoc]

theorem input_length (A : Basis m n) :
    (Spec.svpBits A).length = 2 * (magnitude (Spec.basisFields A) + (2+2*(m*n))) := by
  have len : (Spec.basisFields A).length = 2+2*(m*n) := by
    change (fields A).length+1+1 = _
    rw [GridRAM.fields_length]
    omega
  rw [Spec.svpBits, length_eq, len]

theorem entry_le (A : Basis m n) : entryBits A ≤ (Spec.svpBits A).length := by
  apply (GridRAM.intrinsic A).trans
  rw [length_eq, GridRAM.fields_length, input_length, total_eq]
  omega

theorem height_exact (A : Basis m n) (u : ℕ) :
    Moves.height A u = n * ((Spec.svpBits A).length + u + 2) := by
  simp only [Moves.height, Wire.svpBits_length, Moves.sumNat_eq, Moves.bits_eq]

/-- All envelope arguments are ordinary dimensions and lengths. -/
def uBound (m n w : ℕ) := GridRAM.wordBound m n w

def hBound (m n w : ℕ) := n * (w + uBound m n w + 2)

def wordBudget (m n w qlen : ℕ) :=
  4*uBound m n w + 6*hBound m n w + 132*n + qlen + 100

theorem u_le (A : Basis m n) (hw : (Spec.svpBits A).length ≤ w) :
    Moves.gridExponent A ≤ uBound m n w := by
  apply le_trans _ (GridRAM.word_mono (m := m) (n := n) ((entry_le A).trans hw))
  unfold Moves.gridExponent GridRAM.wordBound
  omega

theorem h_le (A : Basis m n) (hw : (Spec.svpBits A).length ≤ w) :
    Moves.height A (Moves.gridExponent A) ≤ hBound m n w := by
  rw [height_exact, hBound]
  exact Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.add_le_add hw (u_le A hw)) 2)

theorem budget_basic (m n w : ℕ) : m + 6*n + w + 2*(m*n) + 10 ≤ uBound m n w := by
  unfold uBound GridRAM.wordBound
  omega

theorem hot_le (c : Schedule) (n : ℕ) : hot c n ≤ n := Nat.div_le_self ..

#print axioms magnitude
#print axioms input_length
#print axioms height_exact
#print axioms wordBudget

end CVPRelease.MoveCount
