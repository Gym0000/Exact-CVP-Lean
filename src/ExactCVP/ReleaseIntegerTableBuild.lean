import ExactCVP.ReleaseIntegerTableArithmetic

/-!
# Materialized series weights

The minimum is computed once, then the row numerators are stored in order.
The finite ticket reader and its fallback convention operate unchanged on
the resulting vector. No row computation is needed to draw again.
-/

namespace CVPRelease.IntegerTable

open Suffix (Table minimum minimum_spec lookup total tapeBits)
open Finset
open scoped Real

variable {N a : ℕ} (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (b : ℕ)

/-- The complete executable preprocessing step. -/
def build : Table N :=
  let m := minimum v hN
  Suffix.store fun i => numerator b (v i) m Q

theorem lookup_build (i : Fin N) :
    lookup (build v hN Q b) i = numerator b (v i) (minimum v hN) Q :=
  Suffix.lookup_store _ i

theorem lookup_zero (i : Fin N) :
    lookup (build v hN Q 0) i = if v i = minimum v hN then 1 else 0 := by
  rw [lookup_build, numerator_zero]

theorem total_zero :
    total (build v hN Q 0) = #{i | v i = minimum v hN} := by
  rw [Suffix.total_eq_sum]
  simp only [lookup_zero, sum_boole, Nat.cast_id]

/-- At all release precisions a row is exactly the series threshold on
the two integer input words, even if they have a common factor. -/
theorem lookup_coin (hb : 0 < b) (i : Fin N) :
    lookup (build v hN Q b) i =
      Series.coin b (exponentNum (v i) (minimum v hN) Q)
        (exponentDen (v i) (minimum v hN) Q) := by
  rw [lookup_build, numerator_coin hb]

theorem lookup_cutoff (hb : 0 < b) (i : Fin N)
    (hc : (b : ℤ) * exponentDen (v i) (minimum v hN) Q ≤
      exponentNum (v i) (minimum v hN) Q) :
    lookup (build v hN Q b) i = 0 := by
  rw [lookup_coin v hN Q b hb, Series.coin]
  exact ite_eq_left hc

variable (hQ : 0 < Q)
include hQ

theorem lookup_min (i : Fin N) (hi : minimum v hN = v i) :
    lookup (build v hN Q b) i = 2 ^ b := by
  rw [lookup_build, hi, numerator_min _ _ hQ]

theorem lookup_le (i : Fin N) : lookup (build v hN Q b) i ≤ 2 ^ b := by
  rw [lookup_build]
  exact (numerator_spec b ((minimum_spec v hN).1 i) hQ).1

theorem lookup_size (i : Fin N) : (lookup (build v hN Q b) i).size ≤ b + 1 :=
  (Nat.size_le_size (lookup_le v hN Q b hQ i)).trans_eq Nat.size_pow

/-- Scale the stored integer back to the normalization used in the real law. -/
theorem lookup_error (i : Fin N) :
    |(lookup (build v hN Q b) i : ℝ) / 2 ^ b -
      Weights.shiftedGaussian hN (π / (Q : ℝ)) (fun j => (v j : ℝ)) i| ≤ 1 / 2 ^ b := by
  rw [lookup_build, Weights.shiftedGaussian, ← Suffix.minimum_cast]
  have he := (numerator_spec b ((minimum_spec v hN).1 i) hQ).2
  rw [Rat.cast_div, Rat.cast_sub] at he
  convert he using 3
  congr 1
  ring

/-- A full numerator is present even for tied minima or zero precision. -/
theorem total_bounds :
    2 ^ b ≤ total (build v hN Q b) ∧ total (build v hN Q b) ≤ N * 2 ^ b := by
  rw [Suffix.total_eq_sum]
  obtain ⟨i, hi⟩ := (minimum_spec v hN).2
  refine ⟨(lookup_min v hN Q b hQ i hi).ge.trans
    (single_le_sum (f := lookup (build v hN Q b)) (fun _ _ => Nat.zero_le _) (mem_univ i)), ?_⟩
  calc
    _ ≤ ∑ _i : Fin N, 2 ^ b := sum_le_sum fun j _ => lookup_le v hN Q b hQ j
    _ = _ := by simp

theorem total_pos : 0 < total (build v hN Q b) :=
  (Nat.two_pow_pos b).trans_le (total_bounds v hN Q b hQ).1

theorem total_le_pow (ha : N ≤ 2 ^ a) : total (build v hN Q b) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact (total_bounds v hN Q b hQ).2.trans (Nat.mul_le_mul_right _ ha)

theorem total_size (ha : N ≤ 2 ^ a) :
    b + 1 ≤ (total (build v hN Q b)).size ∧
      (total (build v hN Q b)).size ≤ a + b + 1 := by
  have lo := Nat.size_le_size (total_bounds v hN Q b hQ).1
  have hi := Nat.size_le_size (total_le_pow v hN Q b hQ ha)
  rw [Nat.size_pow] at lo hi
  exact ⟨lo, hi⟩

theorem ticket_width (ha : N ≤ 2 ^ a) :
    b ≤ Nat.clog 2 (total (build v hN Q b)) ∧
      Nat.clog 2 (total (build v hN Q b)) ≤ a + b := by
  have lo := Nat.clog_mono_right 2 (total_bounds v hN Q b hQ).1
  rw [Nat.clog_pow _ _ (by decide)] at lo
  exact ⟨lo, (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (total_le_pow v hN Q b hQ ha)⟩

theorem tapeBits_bounds (ha : N ≤ 2 ^ a) (r : ℕ) :
    r * b ≤ tapeBits (build v hN Q b) r ∧ tapeBits (build v hN Q b) r ≤ r * (a + b) :=
  ⟨Nat.mul_le_mul_left _ (ticket_width v hN Q b hQ ha).1,
    Nat.mul_le_mul_left _ (ticket_width v hN Q b hQ ha).2⟩

/-- Includes the number of complete tapes, ticket and storage widths,
and the probability of taking the fallback branch. -/
theorem build_resources (ha : N ≤ 2 ^ a) (p : ℕ) :
    Suffix.Resources (build v hN Q (a + p + 3)) a p := by
  have he : a + (a + p + 3) = 2 * a + p + 3 := by omega
  have hu := total_le_pow v hN Q (a + p + 3) hQ ha
  have hs := total_size v hN Q (a + p + 3) hQ ha
  have hw := ticket_width v hN Q (a + p + 3) hQ ha
  have ht := tapeBits_bounds v hN Q (a + p + 3) hQ ha (p + 2)
  rw [he] at hu hs hw ht
  have hpos := total_pos v hN Q (a+p+3) hQ
  refine ⟨lookup_size v hN Q _ hQ, hpos, ⟨(total_bounds v hN Q _ hQ).1, hu⟩,
    hs, hw, ht, ?_, Suffix.fallbackProb_le _ _ hpos⟩
  rw [Suffix.tape_card]
  exact Nat.pow_le_pow_right (by decide) ht.2

#print axioms build
#print axioms lookup_build
#print axioms lookup_zero
#print axioms total_zero
#print axioms lookup_min
#print axioms lookup_cutoff
#print axioms lookup_le
#print axioms lookup_size
#print axioms lookup_coin
#print axioms lookup_error
#print axioms total_bounds
#print axioms total_pos
#print axioms total_le_pow
#print axioms total_size
#print axioms ticket_width
#print axioms tapeBits_bounds
#print axioms build_resources

end CVPRelease.IntegerTable
