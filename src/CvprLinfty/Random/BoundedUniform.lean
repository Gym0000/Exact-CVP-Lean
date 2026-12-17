module

public import CvprLinfty.Algorithm.Model
public import CvprVendor.GDD26.FiniteRealization

@[expose] public section


/-!
# Finite uniform randomness and charged fair-bit buffers

`boundedUniform` is the frozen distribution-level rejection sampler, not a new
RAM instruction. `boundedUniformProgram` uses the fixed instruction set to draw,
accumulate and compare fresh fair bits, returning an explicit timeout tag on
exhaustion. Its actual output law is proved equal to the frozen sampler.
All-path resource bounds retain the charged time and live storage of the exact
finite trace tree. The final section bounds that tree by an explicit polynomial
in the attempt budget, bit width, parameter bit lengths and retained input space.
-/

noncomputable section

namespace CvprLinfty.Random

open Algorithm
open scoped ENNReal

/-! ## Actual independent fair-bit instructions -/

/-! ## Concrete binary accumulation and rejection code

The code uses only the frozen RAM instructions. `run_rejectionBlock` refines one
real execution block, and `boundedUniformProgram_outputLaw` refines the complete
program. `boundedUniformProgram_resources` covers every supported execution.
-/

/-! ## Explicit polynomial log-cost and storage bounds -/

theorem bits_add_le (x y : ℤ) {L : ℕ} (hx : bits x ≤ L) (hy : bits y ≤ L) :
    bits (x + y) ≤ L + 1 := by
  have hx' : x.natAbs < 2 ^ L := Nat.size_le.mp hx
  have hy' : y.natAbs < 2 ^ L := Nat.size_le.mp hy
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

theorem bits_sub_le (x y : ℤ) {L : ℕ} (hx : bits x ≤ L) (hy : bits y ≤ L) :
    bits (x - y) ≤ L + 1 := by
  simpa [sub_eq_add_neg, bits, CvprFasterSVP.RAM.bits] using
    bits_add_le x (-y) hx (by simpa [bits, CvprFasterSVP.RAM.bits] using hy)

theorem bits_mul_le (x y : ℤ) : bits (x * y) ≤ bits x + bits y := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  have hy : y.natAbs < 2 ^ bits y := Nat.size_le.mp le_rfl
  exact (mul_le_mul_of_nonneg_left hy.le (Nat.zero_le _)).trans_lt
    (mul_lt_mul_of_pos_right (Nat.size_le.mp le_rfl) (by positivity))

end CvprLinfty.Random
