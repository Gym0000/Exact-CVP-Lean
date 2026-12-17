module

public import CVP.BinaryFiber
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted images of a single binary map

One matrix is shared by all records. The computation uses only marginal
fiber sizes and nonnegative summability. When the lower digit is zero,
a record is always selected exactly when its upper digit is also zero.
-/

@[expose] public section
noncomputable section
namespace CVP.BinaryFiber
open Finset

abbrev Maps (r n : ℕ) := Matrix (Fin r) (Fin n) Bit
abbrev Digits (r n : ℕ) := (Fin r → Bit) × (Fin n → Bit)

variable {r n : ℕ} {ι : Type*}

def part (d : ι → Digits r n) (w : ι → ℝ) (A : Maps r n) (i : ι) :=
  if A.mulVec (d i).2 = (d i).1 then w i else 0

def evenPart (d : ι → Digits r n) (w : ι → ℝ) (i : ι) :=
  if d i = 0 then w i else 0

private theorem partial_sum (test : ι → Prop) [DecidablePred test] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (sum : Summable w) :
    Summable fun i => if test i then w i else 0 := by
  refine Summable.of_nonneg_of_le ?_ ?_ sum <;> intro i <;> split <;> simp [hw]

theorem one_record (a : Digits r n) {u : ℝ} (hu : 0 ≤ u) :
    (2:ℝ)^r * (∑ A : Maps r n, if A.mulVec a.2 = a.1 then u else 0) ≤
      (Fintype.card (Maps r n):ℝ) * (u + 2^r * (if a = 0 then u else 0)) := by
  by_cases h : a.2 = 0
  · have eq : a = 0 ↔ a.1 = 0 := ⟨fun h' => by rw [h']; rfl, fun h' => Prod.ext h' h⟩
    by_cases z : a.1 = 0
    · simp only [h, Matrix.mulVec_zero, z, eq, ↓reduceIte, sum_const,
        card_univ, nsmul_eq_mul]
      rw [mul_left_comm, mul_add]
      exact le_add_of_nonneg_left (by positivity)
    · simp [h, eq, z, Ne.symm z]
      positivity
  · have ne : a ≠ 0 := fun e => h (congrArg Prod.snd e)
    rw [← sum_filter, sum_const, nsmul_eq_mul, ite_eq_right ne, mul_zero, add_zero,
      ← mul_assoc, mul_comm ((2:ℝ)^r)]
    exact le_of_eq (congrArg (· * u) (by exact_mod_cast uniform_count a.2 h a.1))

/-- Unnormalized bound. No independence between distinct records is needed. -/
theorem weighted (d : ι → Digits r n) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : Summable w) :
    (2:ℝ)^r * (∑ A : Maps r n, ∑' i, part d w A i) ≤
      (Fintype.card (Maps r n):ℝ) * ((∑' i, w i) + 2^r * ∑' i, evenPart d w i) := by
  have hs (A : Maps r n) (_ : A ∈ Finset.univ) : Summable (part d w A) :=
    partial_sum (fun i => A.mulVec (d i).2 = (d i).1) hw sum
  have he : Summable (evenPart d w) := partial_sum (fun i => d i = 0) hw sum
  have ps := summable_sum hs
  have qs := sum.add (he.mul_left ((2:ℝ)^r))
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left,
    ← tsum_mul_left, ← sum.tsum_add (he.mul_left _), ← tsum_mul_left]
  exact (ps.mul_left _).tsum_le_tsum (fun i => one_record (d i) (hw i)) (qs.mul_left _)

/-- Exact expected cost of selecting complete nonzero fibers. Repetitions
are indexed by the original finite set, not deduplicated by the map. -/
theorem weighted_nonzero (s : Finset ι) (a : ι → Fin n → Bit) (b : ι → Fin r → Bit)
    (w : ι → ℝ) (h : ∀ i ∈ s, a i ≠ 0) :
    (∑ A : Maps r n, ∑ i ∈ s, if A.mulVec (a i) = b i then w i else 0) * (2:ℝ)^r =
      (Fintype.card (Maps r n):ℝ) * ∑ i ∈ s, w i := by
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_right_comm]
  exact congrArg (· * w i) (by exact_mod_cast uniform_count (a i) (h i hi) (b i))

end CVP.BinaryFiber
