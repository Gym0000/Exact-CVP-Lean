import ExactCVP.ReleaseBacksolveTiny
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseQueryRAM
import ExactCVP.ReleaseShortestRAM

/-!
# A fixed original denominator across arbitrary integer basis changes

The Gram computation only needs a common scale. The product of the reduced
entry denominators generally changes under integral basis changes. It is
neither recomputed at each step nor identified with the original scale.
-/
namespace CVPRelease.GramRebase
open CVPBase RationalChart GramCore
open Spec (Basis)
open scoped Matrix

variable {m n k : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
    {A : Basis m n} {t : Fin m → ℚ}

structure Represents (X : Data m n) (y : Column m) (D : ℤ) (A : Basis m n)
    (t : Fin m → ℚ) : Prop where
  pos : 0 < D
  point : ∀ j, (basis X).col j = (D:ℚ) • A.col j
  vector : GramCore.cast y = (D:ℚ) • t

def multiply (X : Data m n) (U : Tiny.Change n) : Data m n :=
  fun j r => dot (fun i => X i r) (fun i => U i j)

def matrix (X : Data m n) : Split.IntTable m n := fun r j => X j r

def projected (X : Data m n) (y : Column m) (k : ℕ) : Split.IntTable m (n-k) :=
  fun r j => (run X y k).cols (Pick.offset k j) r

def scale (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) := (run X y k).denom * D

def cache (D : ℤ) (X : Data m n) (y : Column m) := LevelReuse.extract D X y (run X y n)

theorem original (A : Basis m n) (t : Fin m → ℚ) :
    Represents (GramScale.columns A t) (GramScale.rhs A t) (Twice.inputDen A t) A t := by
  refine ⟨?_,?_,?_⟩
  · rw [Twice.inputDen_eq]; exact Int.natCast_pos.mpr (Distance.denominator_pos A t)
  · intro j
    rw [Twice.inputDen_eq,Int.cast_natCast]
    exact GramScale.point A t j
  · rw [Twice.inputDen_eq,Int.cast_natCast]; exact GramScale.vector A t

namespace Represents
variable (h : Represents X y D A t)
include h

theorem entry (i : Fin m) (j : Fin n) : (X j i:ℚ) = D * A i j := by
  exact (GramInteger.cast_apply (X j) i).trans (congrFun (h.point j) i)

theorem right (U : Tiny.Change n) : Represents (multiply X U) y D
    (A * U.map (Int.castRingHom ℚ)) t := by
  refine ⟨h.pos,fun j => ?_,h.vector⟩
  funext r
  rw [basis_col,← GramInteger.cast_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  rw [multiply,dot_eq,Int.cast_sum,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,h.entry,mul_assoc]
  rfl

theorem stage (s : LLLState m n) (good : s.Represents A) :
    Represents (multiply X s.change) y D s.basis t := by
  have rel := h.right s.change
  rw [← good.coordinates] at rel
  exact rel

theorem independent (ha : LinearIndependent ℚ A.col) :
    LinearIndependent ℚ (basis X).col := by
  rw [show (basis X).col = fun j => (D:ℚ) • A.col j from funext h.point]
  exact ha.units_smul (fun _ => Units.mk0 _ (Int.cast_ne_zero.mpr h.pos.ne'))

theorem span (k : ℕ) :
    rationalSpan (prefixLattice (basis X) k) = rationalSpan (prefixLattice A k) := by
  rw [rationalSpan_prefixLattice,rationalSpan_prefixLattice]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [h.point]
    exact Submodule.smul_mem _ _ (mem_prefixSpan ℚ A.col hj)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have term := Submodule.smul_mem _ (D:ℚ)⁻¹
      (mem_prefixSpan ℚ (basis X).col (k:=k) (j:=j) hj)
    rwa [h.point,inv_smul_smul₀ (Int.cast_ne_zero.mpr h.pos.ne')] at term

theorem scaled (k : ℕ) (x : Fin m → ℚ) :
    projectOff (basis X) k ((D:ℚ) • x) = (D:ℚ) • projectOff A k x := by
  rw [projectOff_eq,projectOff_eq,h.span,map_smul]

theorem gram (i : Fin n) : rationalGS (basis X) i = (D:ℚ) • rationalGS A i := by
  rw [ProjectionBits.rationalGS_eq_projectOff,ProjectionBits.rationalGS_eq_projectOff,
    h.point,h.scaled]

theorem square (i : Fin n) : gsLengthSq (basis X) i = (D:ℚ)^2 * gsLengthSq A i := by
  rw [gsLengthSq,h.gram,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,gsLengthSq]
  ring

theorem coordinate (i : Fin n) (v : Fin m → ℚ) :
    gsCoordinate (basis X) i ((D:ℚ) • v) = gsCoordinate A i v := by
  rw [gsCoordinate,h.gram,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h.square,
    ← mul_assoc,← pow_two,mul_div_mul_left _ _ (pow_ne_zero _
      (Int.cast_ne_zero.mpr h.pos.ne'))]
  rfl

theorem at_cut (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    0 < scale X y D k ∧ QueryRAM.Represents (projected X y k) (scale X y D k)
      (Projector.image A k) ∧
    GramCore.cast (run X y k).target = (scale X y D k:ℚ) • projectOff A k t := by
  obtain ⟨positive,eq,cols,tgt,_⟩ := GramInteger.run_spec (h.independent full) y hk
  refine ⟨by rw [scale,eq]; exact mul_pos positive h.pos,?_,?_⟩
  · intro r j
    have e := cols (Pick.offset k j) (Nat.le_add_right ..)
    rw [h.point,h.scaled,smul_smul] at e
    rw [scale,eq,Int.cast_mul,projected]
    exact (GramInteger.cast_apply _ r).trans (congrFun e r)
  · rw [scale,eq,Int.cast_mul]
    rw [h.vector,h.scaled,smul_smul] at tgt
    exact tgt

theorem selection (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    ShortestRAM.Cleared (Projector.image A k) (projected X y k) (scale X y D k : ℚ) :=
  ⟨Int.cast_pos.mpr (h.at_cut full hk).1,(h.at_cut full hk).2.1⟩

theorem read (full : LinearIndependent ℚ A.col) :
    Backsolve.Target (cache D X y).entries (cache D X y).target A t := by
  have ind := h.independent full
  have correct := GramInteger.run_correct ind y (le_refl n)
  have ratio (i : Fin n) (v : Column m) :
      (dot ((run X y n).cols i) v : ℚ) / (cache D X y).entries i i =
        gsCoordinate (basis X) i (GramCore.cast v) :=
    (correct.pivot i.isLt.le).coordinate ind v
  refine ⟨⟨fun i => (correct.pivot i.isLt.le).diagonal_pos ind,fun i j =>
    (ratio i (X j)).trans ?_⟩,fun i => (ratio i y).trans ?_⟩
  · rw [← basis_col,h.point,h.coordinate]; rfl
  · rw [h.vector,h.coordinate]

end Represents

#print axioms multiply
#print axioms projected
#print axioms scale
#print axioms cache
#print axioms Represents.stage
#print axioms Represents.at_cut
#print axioms Represents.read
end CVPRelease.GramRebase
