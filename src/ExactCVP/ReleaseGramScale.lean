import ExactCVP.ReleaseGramInteger
import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseRationalReader
import ExactCVP.ReleaseProjector

/-!
# Reading the rational prefix geometry from the integer table

Scaling a query changes the behavior of an arbitrary external solver.
Accordingly the recovered column array must be equal to the original
rational projection, not merely proportional to it.
-/
namespace CVPRelease.GramScale

open Spec (Basis Coeff)
open CVPBase CVPBase.Distance RationalChart GramCore
open scoped Matrix

variable {m n k : ℕ} (B : Basis m n) (t : Fin m → ℚ)

def columns : Data m n := fun j i => clear (Twice.inputDen B t) (B i j)
def rhs : Column m := fun i => clear (Twice.inputDen B t) (t i)
def tab := GramCore.run (columns B t) (rhs B t)

def common (k : ℕ) : ℤ := (tab B t k).denom * Twice.inputDen B t

def projection (k : ℕ) : Basis m (n-k) := fun r j =>
  GramInteger.unscale (common B t k) ((tab B t k).cols (Pick.offset k j)) r

def target (k : ℕ) := GramInteger.unscale (common B t k) (tab B t k).target

theorem point (i : Fin n) :
    (basis (columns B t)).col i = (denominator B t : ℚ) • B.col i := by
  rw [basis_col,GramCore.cast_eq]
  funext r
  exact (congrArg (fun d => (clear d (B r i) : ℚ)) (Twice.inputDen_eq B t)).trans
    (clear_eq _ (entry_dvd B t r i))

theorem vector : GramCore.cast (rhs B t) = (denominator B t : ℚ) • t := by
  rw [GramCore.cast_eq]
  funext r
  exact (congrArg (fun d => (clear d (t r) : ℚ)) (Twice.inputDen_eq B t)).trans
    (clear_eq _ (target_dvd B t r))

theorem pos : (0:ℚ) < denominator B t := by exact_mod_cast denominator_pos B t

theorem independent (hB : LinearIndependent ℚ B.col) :
    LinearIndependent ℚ (basis (columns B t)).col := by
  rw [show (basis (columns B t)).col = fun i => (denominator B t : ℚ) • B.col i
    from funext (point B t)]
  exact hB.units_smul (fun _ => Units.mk0 _ (pos B t).ne')

theorem span (k : ℕ) :
    rationalSpan (prefixLattice (basis (columns B t)) k) = rationalSpan (prefixLattice B k) := by
  rw [rationalSpan_prefixLattice,rationalSpan_prefixLattice]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [point]
    exact Submodule.smul_mem _ _ (mem_prefixSpan ℚ B.col hi)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have step := Submodule.smul_mem _ (denominator B t : ℚ)⁻¹
      (mem_prefixSpan ℚ (basis (columns B t)).col (k:=k) (j:=i) hi)
    rwa [point,inv_smul_smul₀ (pos B t).ne'] at step

theorem scaled (k : ℕ) (x : Fin m → ℚ) :
    projectOff (basis (columns B t)) k ((denominator B t : ℚ) • x) =
      (denominator B t : ℚ) • projectOff B k x := by
  rw [projectOff_eq,projectOff_eq,span,map_smul]

theorem gram (i : Fin n) :
    rationalGS (basis (columns B t)) i = (denominator B t : ℚ) • rationalGS B i := by
  rw [ProjectionBits.rationalGS_eq_projectOff, ProjectionBits.rationalGS_eq_projectOff,
    point,scaled]

theorem length (i : Fin n) :
    gsLengthSq (basis (columns B t)) i = (denominator B t : ℚ)^2 * gsLengthSq B i := by
  rw [gsLengthSq,gram,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,gsLengthSq]
  ring

theorem coordinate (i : Fin n) (x : Fin m → ℚ) :
    gsCoordinate (basis (columns B t)) i ((denominator B t : ℚ) • x) =
      gsCoordinate B i x := by
  rw [gsCoordinate,gram,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,length,
    ← mul_assoc,← pow_two,mul_div_mul_left _ _ (pow_ne_zero _ (pos B t).ne')]
  rfl

theorem scaled_table (hB : LinearIndependent ℚ B.col) (hk : k ≤ n) :
    0 < common B t k ∧
    (∀ j : Fin (n-k), GramCore.cast ((tab B t k).cols (Pick.offset k j)) =
      (common B t k : ℚ) • (Projector.image B k).col j) ∧
    GramCore.cast (tab B t k).target = (common B t k : ℚ) • projectOff B k t := by
  obtain ⟨hd,eq,cols,tgt,_⟩ := GramInteger.run_spec (independent B t hB) (rhs B t) hk
  change (tab B t k).denom = _ at eq
  refine ⟨?_,?_,?_⟩
  · rw [common,eq,Twice.inputDen_eq]
    exact mul_pos hd (Int.natCast_pos.mpr (denominator_pos B t))
  · intro j
    rw [common,eq,Int.cast_mul,Int.cast_natCast,Twice.inputDen_eq,Projector.col_image]
    have h := cols (Pick.offset k j) (Nat.le_add_right ..)
    rw [point,scaled,smul_smul] at h
    exact h
  · rw [common,eq,Int.cast_mul,Int.cast_natCast,Twice.inputDen_eq]
    rw [vector,scaled,smul_smul] at tgt
    exact tgt

theorem divide {x : Column m} {y : Fin m → ℚ} {e : ℤ} (pos : 0 < e)
    (good : GramCore.cast x = (e:ℚ) • y) : GramInteger.unscale e x = y := by
  funext i
  rw [GramInteger.unscale,Exact.div_eq,Exact.integer_eq,Exact.integer_eq,GramInteger.cast_apply,
    good, Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]

theorem recover (hB : LinearIndependent ℚ B.col) (hk : k ≤ n) :
    projection B t k = Projector.image B k ∧ target B t k = projectOff B k t := by
  obtain ⟨hp,hx,hy⟩ := scaled_table B t hB hk
  refine ⟨?_,divide hp hy⟩
  ext i j
  exact congrFun (divide hp (hx j)) i

#print axioms projection
#print axioms target
#print axioms recover
end CVPRelease.GramScale
