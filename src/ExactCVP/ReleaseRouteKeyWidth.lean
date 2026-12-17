import ExactCVP.ReleaseRouteKeyVector
import LinftySVP.Algorithm.Model

/-!
# Width of the signed arithmetic

Widths are the magnitude and address widths of the public machine model.
The statements concern the values computed by the reference functions.
They make no assumption about storage or the cost of a physical instruction.
-/

namespace CVPRelease.RouteKey

open CVP CVP.BinaryFiber CVP.IntegerAveraging
open LinftySVP.Algorithm (bits addressBits)

variable {d m n w j J : ℕ}

theorem dimension (order : Fin n ≃ Fin (15*d) ⊕ Fin m) : n = 15*d + m := by
  simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr order

theorem addressBits_le (a : ℕ) : addressBits a ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem bits_iff {z : ℤ} {k : ℕ} : bits z ≤ k ↔ z.natAbs < 2 ^ k := Nat.size_le

theorem nonneg_bits {z : ℤ} {k : ℕ} (hz : 0 ≤ z) (hu : z < 2 ^ k) : bits z ≤ k := by
  apply bits_iff.mpr
  have h : (z.natAbs : ℤ) < 2 ^ k := by rw [Int.natAbs_of_nonneg hz]; exact hu
  exact_mod_cast h

/-- Subtracting two bounded signed numbers needs at most one more bit. -/
theorem sub_width {x y : ℤ} {k : ℕ} (hx : bits x ≤ k) (hy : bits y ≤ k) :
    bits (x-y) ≤ k+1 := by
  apply bits_iff.mpr
  rw [pow_succ, Nat.mul_two]
  exact (Int.natAbs_sub_le x y).trans_lt (Nat.add_lt_add (bits_iff.mp hx) (bits_iff.mp hy))

theorem sum_magnitude (xs : List ℤ) (h : ∀ v ∈ xs, bits v ≤ w) :
    xs.sum.natAbs ≤ xs.length * 2 ^ w := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨hv, hs⟩ := List.forall_mem_cons.mp h
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (bits_iff.mp hv).le (ih hs))

section Rows

variable (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {x : Vec n} (hx : ∀ i, bits (x i) ≤ w)

theorem binary_lift (i : Fin (15*d)) (k : Fin m) :
    (M i k).val = 0 ∨ (M i k).val = 1 := by
  have h : (M i k).val < 2 := ZMod.val_lt _
  omega

include hx

theorem term_width (i : Fin (15*d)) (k : Fin m) : bits (term M order x i k) ≤ w := by
  rcases binary_lift M i k with h | h
  · rw [term, h, Nat.cast_zero, zero_mul]
    exact Nat.zero_le _
  · rw [term, h, Nat.cast_one, one_mul]
    exact hx _

/-- Any sublist suffices. In particular the bound applies at every fold iteration. -/
theorem partial_magnitude (i : Fin (15*d)) {ys : List ℤ}
    (sub : ys.Sublist (terms M order x i)) :
    (ys.foldl (· + ·) 0).natAbs ≤ m * 2 ^ w := by
  rw [← List.sum_eq_foldl]
  have len : ys.length ≤ m := by
    simpa only [terms, List.length_ofFn] using sub.length_le
  refine (sum_magnitude ys ?_).trans (Nat.mul_le_mul_right _ len)
  intro v hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (sub.subset hv)
  exact term_width M order hx i k

theorem partial_width (i : Fin (15*d)) (t : ℕ) :
    bits (((terms M order x i).take t).foldl (· + ·) 0) ≤ w + addressBits m := by
  apply bits_iff.mpr
  rw [pow_add, mul_comm]
  exact (partial_magnitude M order hx i (List.take_sublist t _)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self m) (by positivity))

theorem sheared_magnitude (t : Fin (15*d) ⊕ Fin m) :
    (sheared M order x t).natAbs ≤ (m+1) * 2 ^ w := by
  rw [Nat.succ_mul]
  cases t with
  | inl i =>
    rw [sheared, Nat.add_comm (_ * _)]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (bits_iff.mp (hx _)).le
      (partial_magnitude M order hx i (List.Sublist.refl _)))
  | inr k =>
    rw [sheared]
    exact (bits_iff.mp (hx _)).le.trans (Nat.le_add_left ..)

theorem sheared_width (t : Fin (15*d) ⊕ Fin m) :
    bits (sheared M order x t) ≤ w + addressBits (m+1) := by
  apply bits_iff.mpr
  rw [pow_add, mul_comm]
  exact (sheared_magnitude M order hx t).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self (m+1)) (by positivity))

end Rows

/-- Bounds on the arithmetic inside the upstream block counter, including its
residual-circuit cutoff. No division by the block dimension is used. -/
theorem visit_arithmetic (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (hj : j ≤ J)
    (i : Fin (15*d)) :
    let c := CircleKeys.blocks j
    c ≤ J+12 ∧ c/15 ≤ J+12 ∧ c%15 < 15 ∧ (c%15)*d ≤ n ∧
      CircleKeys.visits d j i ≤ (J+2)/3 := by
  intro c
  have hc : c ≤ J+12 := by
    unfold c
    cases j <;> simp only [CircleKeys.blocks] <;> omega
  have hcut := Nat.mul_le_mul_right d (Nat.mod_lt c (by decide : 0 < 15)).le
  have hn := dimension order
  have hv := CircleKeys.visits_le d j i
  exact ⟨hc, (Nat.div_le_self ..).trans hc, Nat.mod_lt _ (by decide), by omega, by omega⟩

/-- All repeated doublings up to and including the extra factor of two fit. -/
theorem power_width (hj : j ≤ J) (i : Fin (15*d)) {k : ℕ}
    (hk : k ≤ CircleKeys.visits d j i + 1) :
    bits ((2 : ℤ) ^ k) ≤ residueBits J + 1 := by
  change ((2 : ℤ) ^ k).natAbs.size ≤ _
  rw [Int.natAbs_pow]
  change (2 ^ k : ℕ).size ≤ _
  rw [Nat.size_pow]
  have hv := CircleKeys.visits_le d j i
  unfold residueBits
  omega

theorem modulus_width (hj : j ≤ J) (t : Fin (15*d) ⊕ Fin m) :
    bits (modulus d j t) ≤ residueBits J + 1 := by
  obtain ⟨hp, hu⟩ := modulus_bounds j t
  exact nonneg_bits hp.le (hu.trans_lt (pow_lt_pow_right₀ (by decide)
    (Nat.lt_succ_of_le (residueBits_mono hj))))

theorem vectorKey_width (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (hj : j ≤ J) (x : Vec n) (i : Fin n) :
    bits (vectorKey M order j x i) ≤ residueBits J := by
  obtain ⟨hl, hu⟩ := vectorKey_range M order j x i
  exact (nonneg_bits hl hu).trans (residueBits_mono hj)

/-- Uniform bounds for a coordinate, including an implementation of remainder
as subtraction of the product of the Euclidean quotient and the divisor. -/
theorem division_width (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (hj : j ≤ J) {x : Vec n} (hx : ∀ i, bits (x i) ≤ w) (i : Fin n) :
    let z := if j = 0 then x i else sheared M order x (order i)
    let q := if j = 0 then (2 : ℤ) else modulus d j (order i)
    let W := w + addressBits (m+1)
    vectorKey M order j x i = z % q ∧ 0 < q ∧
      bits z ≤ W ∧ bits q ≤ residueBits J + 1 ∧ bits (z/q) ≤ W ∧
      bits (z/q*q) ≤ max W (residueBits J) + 1 ∧ bits (z%q) ≤ residueBits J := by
  intro z q W
  have he : vectorKey M order j x i = z % q := by
    by_cases h : j = 0
    · subst j
      rfl
    · rw [vectorKey, ite_eq_right h, show z = _ from ite_eq_right h,
        show q = _ from ite_eq_right h]
      rfl
  have hz : bits z ≤ W := by
    unfold z
    split
    · exact (hx i).trans (Nat.le_add_right ..)
    · exact sheared_width M order hx _
  have hq : 0 < q ∧ bits q ≤ residueBits J + 1 := by
    unfold q
    split
    · have h : bits 2 = 2 := rfl
      exact ⟨by decide, by rw [h]; unfold residueBits; omega⟩
    · exact ⟨(modulus_bounds j _).1, modulus_width hj _⟩
  have hr : bits (z%q) ≤ residueBits J := he ▸ vectorKey_width M order hj x i
  refine ⟨he, hq.1, hz, hq.2, (Nat.size_le_size (Int.natAbs_ediv_le_natAbs z q)).trans hz,
    ?_, hr⟩
  rw [show z/q*q = z-z%q by exact eq_sub_of_add_eq (Int.ediv_mul_add_emod z q)]
  exact sub_width (hz.trans (le_max_left ..)) (hr.trans (le_max_right ..))

/-- Convert between the upstream absolute bound and machine magnitude bits,
including the case where the only representable coordinate is zero. -/
theorem bounded_iff_width (x : Vec n) (w : ℕ) :
    CircleTree.Bounded (2^w - 1) x ↔ ∀ i, bits (x i) ≤ w := by
  unfold CircleTree.Bounded
  apply forall_congr'
  intro i
  rw [bits_iff, ← Int.natCast_natAbs, Nat.cast_le]
  have hp : 0 < (2 : ℕ)^w := by positivity
  omega

/-- One common width for all signed intermediate values of the row
computation. The visit counter's natural-number work is in `visit_arithmetic`. -/
theorem vectorKey_intermediates (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (hj : j ≤ J) {x : Vec n} (hx : ∀ i, bits (x i) ≤ w) :
    let W := max (w + addressBits (m+1)) (residueBits J) + 1
    W ≤ w + n + J + 2 ∧
    (∀ i k, bits (term M order x i k) ≤ W) ∧
    (∀ i t, bits (((terms M order x i).take t).foldl (· + ·) 0) ≤ W) ∧
    (∀ t, bits (sheared M order x t) ≤ W) ∧
    (∀ i k, k ≤ CircleKeys.visits d j i + 1 → bits ((2 : ℤ) ^ k) ≤ W) ∧
    (∀ i, let z := if j = 0 then x i else sheared M order x (order i)
          let q := if j = 0 then (2 : ℤ) else modulus d j (order i)
          bits z ≤ W ∧ bits q ≤ W ∧ bits (z/q) ≤ W ∧ bits (z/q*q) ≤ W ∧
            bits (vectorKey M order j x i) ≤ W) := by
  intro W
  have hm : addressBits m ≤ addressBits (m+1) := Nat.size_le_size (Nat.le_succ _)
  have hw : w + addressBits (m+1) ≤ W := by unfold W; omega
  have hr : residueBits J + 1 ≤ W := by unfold W; omega
  refine ⟨?_, fun i k => (term_width M order hx i k).trans (by omega),
    fun i t => (partial_width M order hx i t).trans (by omega),
    fun t => (sheared_width M order hx t).trans hw,
    fun i _ hk => (power_width hj i hk).trans hr, ?_⟩
  · have hd := dimension order
    have hb := addressBits_le (m+1)
    unfold W residueBits
    omega
  · intro i z q
    obtain ⟨he, _, hz, hq, hdiv, hprod, hrem⟩ := division_width M order hj hx i
    exact ⟨hz.trans hw, hq.trans (by omega), hdiv.trans hw, hprod,
      by rw [he]; exact hrem.trans (by omega)⟩

end CVPRelease.RouteKey
