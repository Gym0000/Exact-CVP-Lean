import ExactCVP.ReleaseSplitInteger
import ExactCVP.Base

/-!
# Signed edge arithmetic

The physical loop visits coordinates from right to left. At countdown value
`k` the accumulator holds precisely the part indexed by `k ≤ r.val`.
All word bounds below count magnitude bits, as in the RAM cost model.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm

variable {d w : ℕ} {x y : Fin d → ℤ}

/-- One multiplication after two additions suffices for a coordinate. -/
def term (a b : ℤ) : ℤ := a * (a + (b + b))

theorem term_eq (a b : ℤ) : term a b = a * a + 2 * a * b := by
  unfold term
  ring

/-- Range of a signed input row. Zero bits is allowed for the zero row. -/
def Fits (w : ℕ) (x : Fin d → ℤ) : Prop := ∀ i, bits (x i) ≤ w

/-- The product costs at most `2*w+2` bits. The sum needs only `d.size`
further bits, regardless of cancellation. -/
def accWidth (w d : ℕ) : ℕ := 2*w + 2 + d.size

/-- Arithmetic invariant of the countdown, including both endpoints. -/
noncomputable def suffix (x y : Fin d → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin d with k ≤ i.val, term (x i) (y i)

theorem suffix_start (x y : Fin d → ℤ) : suffix x y d = 0 := by
  simp [suffix, Nat.not_le_of_gt (Fin.isLt _)]

theorem suffix_step (x y : Fin d → ℤ) (i : Fin d) :
    suffix x y i.val = term (x i) (y i) + suffix x y (i.val + 1) := by
  let s := Finset.univ.filter fun j : Fin d => i.val + 1 ≤ j.val
  have cut : (Finset.univ.filter fun j : Fin d => i.val ≤ j.val) = insert i s := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have fresh : i ∉ s := by simp [s]
  unfold suffix
  rw [cut, Finset.sum_insert fresh]

theorem suffix_end (x y : Fin d → ℤ) : suffix x y 0 = Split.intEdge x y := by
  unfold Split.intEdge
  rw [← List.sum_eq_foldr, List.sum_ofFn]
  simp [suffix, term_eq]

/-- Widths of the three non-accumulator arithmetic results in instruction order. -/
theorem term_bits {a b : ℤ} (ha : bits a ≤ w) (hb : bits b ≤ w) :
    bits (b + b) ≤ w+1 ∧ bits (a + (b + b)) ≤ w+2 ∧ bits (term a b) ≤ 2*w+2 := by
  have dbl := bits_add_bound b b hb hb
  have add := bits_add_bound a _ (ha.trans (Nat.le_succ _)) dbl
  exact ⟨dbl, add, (bits_mul_bound ..).trans (by omega)⟩

/-- This holds for *every* suffix. The caller supplies only coordinate widths. -/
theorem suffix_bits (hx : Fits w x) (hy : Fits w y) (k : ℕ) :
    bits (suffix x y k) ≤ accWidth w d := by
  let s := Finset.univ.filter fun i : Fin d => k ≤ i.val
  have card : s.card ≤ d := by
    simpa using Finset.card_le_univ s
  apply Nat.size_le.mpr
  rw [accWidth, pow_add]
  calc
    _ ≤ ∑ i ∈ s, (term (x i) (y i)).natAbs := Int.natAbs_sum_le s _
    _ ≤ ∑ _i ∈ s, 2^(2*w+2) := Finset.sum_le_sum fun i _ =>
      (Nat.size_le.mp (term_bits (hx i) (hy i)).2.2).le
    _ = 2^(2*w+2) * s.card := by simp [Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (card.trans_lt (Nat.lt_size_self d)) (by positivity)

theorem score_bits (hx : Fits w x) (hy : Fits w y) :
    bits (Split.intEdge x y) ≤ accWidth w d := by
  rw [← suffix_end]
  exact suffix_bits hx hy _

#print axioms term
#print axioms suffix_bits
#print axioms score_bits

end CVPRelease.Edge
