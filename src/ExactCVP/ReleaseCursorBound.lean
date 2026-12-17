import Mathlib

/-!
# Cursor bound for iterated allocations

If a cursor `F` evolves by `F (i+1) ≤ F i + w i * (s + (F i).size + 1)^d` with total
weight `∑ w i ≤ K`, then the binary length of every `F i` is bounded by the explicit
polynomial `W d s F0.size K.size = 16 * (F0.size + K.size + s + d + 8)^2`,
independently of the number of steps `N`.
-/

namespace CVPRelease.CursorBound

open Finset

/-- The explicit polynomial word-size bound. Arguments: exponent `d`, offset `s`,
binary length `a` of the initial bound, binary length `b` of the weight budget. -/
def W (d s a b : Nat) : Nat := 16 * ((a + b + s + d + 8) * (a + b + s + d + 8))

/-- Bound for the two-cost analogue: exponents `d e`, offset `s`, binary lengths
`a` (initial), `b` and `c` (the two weight budgets). -/
def W2 (d e s a b c : Nat) : Nat := W (d + e) s a (b + c + 1)

theorem W_def (d s a b : Nat) : W d s a b = 16 * (a + b + s + d + 8) ^ 2 := by
  unfold W; ring

theorem W2_def (d e s a b c : Nat) :
    W2 d e s a b c = 16 * (a + (b + c + 1) + s + (d + e) + 8) ^ 2 := by
  unfold W2; rw [W_def]

/-- The base of the cost polynomial at the bound is at most `2^(3Y)`. -/
theorem base_le (d s a b : Nat) :
    s + W d s a b + 1 ≤ 2 ^ (3 * (a + b + s + d + 8)) := by
  have h1 : a + b + s + d + 8 < 2 ^ (a + b + s + d + 8) := Nat.lt_two_pow_self
  have h4 : 2 ^ 8 ≤ 2 ^ (a + b + s + d + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (3 * (a + b + s + d + 8)) =
      2 ^ (a + b + s + d + 8) * 2 ^ (a + b + s + d + 8) * 2 ^ (a + b + s + d + 8) := by
    rw [show 3 * (a + b + s + d + 8) =
      (a + b + s + d + 8) + (a + b + s + d + 8) + (a + b + s + d + 8) by ring, pow_add, pow_add]
  rw [h3, W_def]
  generalize 2 ^ (a + b + s + d + 8) = P at h1 h4 ⊢
  norm_num at h4
  have h2 : (a + b + s + d + 8) * (a + b + s + d + 8) < P * P := Nat.mul_lt_mul'' h1 h1
  nlinarith

/-- Key inequality: the largest possible cursor value stays below `2^W`. -/
theorem key (d s F0 K a b : Nat) (hF0 : F0 < 2 ^ a) (hKb : K < 2 ^ b) :
    F0 + K * (s + W d s a b + 1) ^ d < 2 ^ (W d s a b) := by
  have hB : (s + W d s a b + 1) ^ d ≤ 2 ^ (3 * (a + b + s + d + 8) * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (base_le d s a b) d
  have hKB : K * (s + W d s a b + 1) ^ d ≤ 2 ^ b * 2 ^ (3 * (a + b + s + d + 8) * d) :=
    Nat.mul_le_mul hKb.le hB
  have hY1 : a + 1 ≤ a + b + s + d + 8 := by omega
  have hY2 : b + 1 ≤ a + b + s + d + 8 := by omega
  have hY3 : d ≤ a + b + s + d + 8 := by omega
  have hYY : a + b + s + d + 8 ≤ (a + b + s + d + 8) * (a + b + s + d + 8) :=
    Nat.le_mul_self _
  have hYd : (a + b + s + d + 8) * d ≤ (a + b + s + d + 8) * (a + b + s + d + 8) :=
    Nat.mul_le_mul_left _ hY3
  have e1 : a + 1 ≤ W d s a b := by unfold W; omega
  have e2 : b + 3 * (a + b + s + d + 8) * d + 1 ≤ W d s a b := by
    unfold W; rw [Nat.mul_assoc]; omega
  have p1 : 2 ^ (a + 1) ≤ 2 ^ (W d s a b) := Nat.pow_le_pow_right (by norm_num) e1
  have p2 : 2 ^ (b + 3 * (a + b + s + d + 8) * d + 1) ≤ 2 ^ (W d s a b) :=
    Nat.pow_le_pow_right (by norm_num) e2
  rw [pow_succ] at p1 p2
  rw [pow_add] at p2
  generalize 2 ^ b * 2 ^ (3 * (a + b + s + d + 8) * d) = Q at hKB p2
  generalize K * (s + W d s a b + 1) ^ d = R at hKB ⊢
  generalize 2 ^ a = A at hF0 p1
  omega

/-- Core statement with arbitrary binary-length witnesses `a` and `b`:
the additive prefix bound and the size bound simultaneously. -/
theorem core (N d s F0 K a b : Nat) (F w : Nat → Nat)
    (hF0 : F0 < 2 ^ a) (hKb : K < 2 ^ b) (h0 : F 0 ≤ F0)
    (hK : ∑ i ∈ range N, w i ≤ K)
    (hstep : ∀ i < N, F (i + 1) ≤ F i + w i * (s + (F i).size + 1) ^ d) :
    ∀ i ≤ N, F i ≤ F0 + (∑ j ∈ range i, w j) * (s + W d s a b + 1) ^ d ∧
      (F i).size ≤ W d s a b := by
  have hkey := key d s F0 K a b hF0 hKb
  -- from the prefix bound, deduce the size bound
  have hsz : ∀ i ≤ N, F i ≤ F0 + (∑ j ∈ range i, w j) * (s + W d s a b + 1) ^ d →
      (F i).size ≤ W d s a b := by
    intro i hi hFi
    have hsub : ∑ j ∈ range i, w j ≤ K :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hi)) hK
    have : (∑ j ∈ range i, w j) * (s + W d s a b + 1) ^ d ≤ K * (s + W d s a b + 1) ^ d :=
      Nat.mul_le_mul_right _ hsub
    exact Nat.size_le.mpr (by omega)
  have hpre : ∀ i ≤ N, F i ≤ F0 + (∑ j ∈ range i, w j) * (s + W d s a b + 1) ^ d := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have hFi := ih (by omega)
      have hs := hsz i (by omega) hFi
      have hc : (s + (F i).size + 1) ^ d ≤ (s + W d s a b + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have := hstep i (by omega)
      have hm : w i * (s + (F i).size + 1) ^ d ≤ w i * (s + W d s a b + 1) ^ d :=
        Nat.mul_le_mul_left _ hc
      rw [Finset.sum_range_succ, add_mul]
      omega
  intro i hi
  exact ⟨hpre i hi, hsz i hi (hpre i hi)⟩

/-- **Main theorem.** Uniform explicit bound on the binary length of the cursor. -/
theorem size_le_W (N d s F0 K : Nat) (F w : Nat → Nat) (h0 : F 0 ≤ F0)
    (hK : ∑ i ∈ range N, w i ≤ K)
    (hstep : ∀ i < N, F (i + 1) ≤ F i + w i * (s + (F i).size + 1) ^ d) :
    ∀ i ≤ N, (F i).size ≤ W d s F0.size K.size := fun i hi =>
  (core N d s F0 K F0.size K.size F w (Nat.lt_size_self F0) (Nat.lt_size_self K) h0 hK hstep i hi).2

/-- **Additive prefix bound** with the actual partial sum of weights and uniform `W`. -/
theorem prefix_le (N d s F0 K : Nat) (F w : Nat → Nat) (h0 : F 0 ≤ F0)
    (hK : ∑ i ∈ range N, w i ≤ K)
    (hstep : ∀ i < N, F (i + 1) ≤ F i + w i * (s + (F i).size + 1) ^ d) :
    ∀ i ≤ N, F i ≤ F0 + (∑ j ∈ range i, w j) * (s + W d s F0.size K.size + 1) ^ d :=
  fun i hi =>
  (core N d s F0 K F0.size K.size F w (Nat.lt_size_self F0) (Nat.lt_size_self K) h0 hK hstep i hi).1

/-- Reduction of a two-term cost to a single-term cost. -/
theorem two_cost_le (w v x d e : Nat) :
    w * (x + 1) ^ d + v * (x + 1) ^ e ≤ (w + v) * (x + 1) ^ (d + e) := by
  have hd : (x + 1) ^ d ≤ (x + 1) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have he : (x + 1) ^ e ≤ (x + 1) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ he)

theorem add_lt_two_pow (K L b c : Nat) (hK : K < 2 ^ b) (hL : L < 2 ^ c) :
    K + L < 2 ^ (b + c + 1) := by
  have h1 : 2 ^ b ≤ 2 ^ (b + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ c ≤ 2 ^ (b + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

/-- Core of the two-cost analogue: prefix bound and size bound. -/
theorem core_sum (N d e s F0 K L : Nat) (F w v : Nat → Nat) (h0 : F 0 ≤ F0)
    (hK : ∑ i ∈ range N, w i ≤ K) (hL : ∑ i ∈ range N, v i ≤ L)
    (hstep : ∀ i < N, F (i + 1) ≤
      F i + w i * (s + (F i).size + 1) ^ d + v i * (s + (F i).size + 1) ^ e) :
    ∀ i ≤ N, F i ≤ F0 + (∑ j ∈ range i, (w j + v j)) *
        (s + W2 d e s F0.size K.size L.size + 1) ^ (d + e) ∧
      (F i).size ≤ W2 d e s F0.size K.size L.size := by
  have hKL : ∑ i ∈ range N, (w i + v i) ≤ K + L := by
    rw [Finset.sum_add_distrib]; omega
  have hstep' : ∀ i < N, F (i + 1) ≤
      F i + (w i + v i) * (s + (F i).size + 1) ^ (d + e) := by
    intro i hi
    have := hstep i hi
    have := two_cost_le (w i) (v i) (s + (F i).size) d e
    omega
  exact core N (d + e) s F0 (K + L) F0.size (K.size + L.size + 1) F (fun i => w i + v i)
    (Nat.lt_size_self F0)
    (add_lt_two_pow K L _ _ (Nat.lt_size_self K) (Nat.lt_size_self L)) h0 hKL hstep'

/-- **Sum-cost analogue, size bound.** -/
theorem size_le_W2 (N d e s F0 K L : Nat) (F w v : Nat → Nat) (h0 : F 0 ≤ F0)
    (hK : ∑ i ∈ range N, w i ≤ K) (hL : ∑ i ∈ range N, v i ≤ L)
    (hstep : ∀ i < N, F (i + 1) ≤
      F i + w i * (s + (F i).size + 1) ^ d + v i * (s + (F i).size + 1) ^ e) :
    ∀ i ≤ N, (F i).size ≤ W2 d e s F0.size K.size L.size := fun i hi =>
  (core_sum N d e s F0 K L F w v h0 hK hL hstep i hi).2

/-- **Sum-cost analogue, additive prefix bound.** -/
theorem prefix_le_sum (N d e s F0 K L : Nat) (F w v : Nat → Nat) (h0 : F 0 ≤ F0)
    (hK : ∑ i ∈ range N, w i ≤ K) (hL : ∑ i ∈ range N, v i ≤ L)
    (hstep : ∀ i < N, F (i + 1) ≤
      F i + w i * (s + (F i).size + 1) ^ d + v i * (s + (F i).size + 1) ^ e) :
    ∀ i ≤ N, F i ≤ F0 + (∑ j ∈ range i, (w j + v j)) *
        (s + W2 d e s F0.size K.size L.size + 1) ^ (d + e) := fun i hi =>
  (core_sum N d e s F0 K L F w v h0 hK hL hstep i hi).1

end CVPRelease.CursorBound

#print axioms CVPRelease.CursorBound.W
#print axioms CVPRelease.CursorBound.W2
#print axioms CVPRelease.CursorBound.size_le_W
#print axioms CVPRelease.CursorBound.prefix_le
#print axioms CVPRelease.CursorBound.size_le_W2
#print axioms CVPRelease.CursorBound.prefix_le_sum
