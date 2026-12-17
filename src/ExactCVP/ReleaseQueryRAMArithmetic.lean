import ExactCVP.ReleaseQueryRAMLayout

/-! # An integer dot divided once gives the exact rational query -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

/-- A common denominator representation, with no coprimality conditions. -/
def Represents (X : Mat m n) (e : ℤ) (A : Basis m n) : Prop :=
  ∀ i j, (X i j : ℚ) = (e : ℚ) * A i j

def rational (X : Mat m n) (e : ℤ) : Basis m n :=
  fun i j => (X i j : ℚ) / (e : ℚ)

def dot (X : Mat m n) (D : Mat n n) (i : Fin m) (j : Fin n) : ℤ :=
  dotProduct (X i) (fun h => D h j)

theorem rational_rep (X : Mat m n) (he : 0 < e) : Represents X e (rational X e) := by
  intro i j
  exact (mul_div_cancel₀ _ (show (e : ℚ) ≠ 0 by exact_mod_cast he.ne')).symm

theorem twice_rep (A : Basis m n) (t : Fin m → ℚ) :
    Represents (Twice.prepare A t t 0).matrix (Twice.inputDen A t) A := by
  intro i j
  change (CVPBase.Distance.clear (Twice.inputDen A t) (A i j) : ℚ) = _
  rw [Int.cast_natCast, Twice.inputDen_eq]
  exact CVPBase.Distance.clear_eq _ (CVPBase.Distance.entry_dvd A t i j)

/-- Physical integer suffix, in matrix order, of a fraction-free projection table. -/
def suffix (A : Basis m n) (t : Fin m → ℚ) (k : ℕ) : Mat m (n-k) :=
  fun i j => (GramScale.tab A t k).cols (Pick.offset k j) i

theorem suffix_rep (t : Fin m → ℚ) (hA : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    0 < GramScale.common A t k ∧
    Represents (suffix A t k) (GramScale.common A t k) (Projector.image A k) := by
  obtain ⟨pos, cols, _⟩ := GramScale.scaled_table A t hA hk
  refine ⟨pos, fun i j => ?_⟩
  have h := congrFun (cols j) i
  rw [GramCore.cast_eq] at h
  exact h

theorem entry_eq (rep : Represents X e A) (pos : 0 < e) (D : Mat n n) (i : Fin m) (j : Fin n) :
    (dot X D i j : ℚ) / (e : ℚ) = Rect.computeQuery A D i j := by
  rw [Rect.computeQuery_eq, Matrix.mul_apply, dot, dotProduct, Int.cast_sum, div_eq_iff
    (show (e : ℚ) ≠ 0 by exact_mod_cast pos.ne'), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Int.cast_mul, rep]
  change (e : ℚ) * A i h * D h j = A i h * (D h j : ℚ) * e
  ring

theorem Bounds.dot_bits (h : Bounds w e X D) (i : Fin m) (j : Fin n) :
    bits (dot X D i j) ≤ MatVec.sumWidth w n := by
  rw [dot, ← MatVec.partial_end]
  exact MatVec.partial_bits (h.left i) (fun a => h.right a j) _

theorem Bounds.entry (h : Bounds w e X D) (rep : Represents X e A) (i : Fin m) (j : Fin n) :
    (Rect.computeQuery A D i j).num.natAbs.size ≤ width m n w ∧
    (Rect.computeQuery A D i j).den.size ≤ width m n w := by
  rw [← entry_eq rep h.pos]
  exact LinftySVP.Implementation.FractionNormalize.canonical_width _ _ h.pos _
    ((h.dot_bits i j).trans acc_le) (h.denom.trans (by unfold width; omega))

theorem Bounds.fields (h : Bounds w e X D) (rep : Represents X e A) :
    OutStream.Widths (Spec.basisFields (Rect.computeQuery A D)) (width m n w) :=
  OutStream.basis_widths _ (by unfold width; omega) (by unfold width; omega) (h.entry rep)

theorem identity_eq (A : Basis m n) : Rect.computeQuery A 1 = A := by
  rw [Rect.computeQuery_eq, map_one, Matrix.mul_one]

#print axioms entry_eq
#print axioms Bounds.fields
#print axioms suffix_rep

end CVPRelease.QueryRAM
