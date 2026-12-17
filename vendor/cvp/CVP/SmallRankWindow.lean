module

public import CVP.SmallRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smaller integer window for each fixed suffix

A residual comparison discards the contributions of the already fixed
coordinates. This leaves a geometric sum of earlier squared lengths.
The final rounding argument works with either convention at ties.
-/

public section
namespace CVP.SmallRank
open CVP.Candidates

theorem window (j : ℕ) (a z : ℤ) (c : ℚ)
    (ha : |(a : ℚ) - c| ≤ 1/2)
    (h : 4*((z : ℚ) - c)^2 ≤ (2:ℚ)^(j+1)-1) :
    |z-a| ≤ (2:ℤ)^(j/2) := by
  have pow : (2:ℚ)^(j+1) ≤ 4 * ((2:ℚ)^(j/2))^2 := by
    have le : j+1 ≤ 2 + j/2 * 2 := by omega
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) le
    rw [pow_add _ 2 (j/2 * 2), pow_mul] at hle
    norm_num at hle
    exact hle
  by_contra! he
  have step : (2:ℤ)^(j/2) + 1 ≤ |z-a| := he
  have step' : (2:ℚ)^(j/2) + 1 ≤ |(z:ℚ) - a| := by exact_mod_cast step
  have tri := abs_sub_le (z:ℚ) c (a:ℚ)
  rw [abs_sub_comm c] at tri
  have lo : (2:ℚ)^(j/2) ≤ |(z:ℚ) - c| := by linarith only [step', tri, ha]
  have hi := pow_le_pow_left₀ (by positivity) lo 2
  rw [sq_abs] at hi
  linarith only [h, hi, pow]

variable {m n : ℕ} (T : Triangular n) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)

def prefixWeight (j : Fin n) : ℚ := ∑ i, if i ≤ j then T.weight i else 0

theorem geometric_prefix (j : Fin n) :
    prefixWeight T j ≤ (2^(j.val+1)-1) * T.weight j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    have e (i : Fin n) : i ≤ ⟨0, hj⟩ ↔ i = ⟨0,hj⟩ := by
      rw [Fin.le_def, Fin.ext_iff]
      exact Nat.le_zero
    simp only [prefixWeight, e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  | succ j ih =>
    let a : Fin n := ⟨j, by omega⟩
    let b : Fin n := ⟨j+1,hj⟩
    have sum : prefixWeight T b = prefixWeight T a + T.weight b := by
      have split (i : Fin n) : (if i ≤ b then T.weight i else 0) =
          (if i ≤ a then T.weight i else 0) + (if i = b then T.weight i else 0) := by
        by_cases eq : i = b
        · subst i
          have no : ¬ b ≤ a := Nat.not_succ_le_self j
          simp [no]
        · have ne : i.val ≠ j+1 := fun h => eq (Fin.ext h)
          have iff' : i ≤ b ↔ i ≤ a := by
            change i.val ≤ j+1 ↔ i.val ≤ j
            omega
          simp only [ite_eq_right eq, add_zero, iff']
      simp only [prefixWeight, split, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have ih' : prefixWeight T a ≤ (2^(j+1)-1) * T.weight a := ih a.isLt
    have pos : 0 ≤ (2:ℚ)^(j+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h := ih'.trans (mul_le_mul_of_nonneg_left (T.adjacent a b rfl) pos)
    change prefixWeight T b ≤ (2^(j+1+1)-1) * T.weight b
    rw [sum, pow_succ _ (j+1)]
    linarith only [h]

theorem prefix_energy (rep : Represents T B t) {z : Coeff n} (hz : Closest B t z) (j : Fin n) :
    4 * term T z j ≤ prefixWeight T j := by
  let y := nearest T (j.val+1) z
  obtain ⟨keep, small⟩ := nearest_spec T (j.val+1) j.isLt z
  have hmin := (rep z y).mp (hz y)
  have each (i : Fin n) :
      4 * (term T y i - term T z i) + (if i = j then 4 * term T z j else 0) ≤
        if i ≤ j then T.weight i else 0 := by
    by_cases hij : i ≤ j
    · have hi : term T y i ≤ T.weight i / 4 := small i (Nat.lt_succ_of_le hij)
      have h0 : 0 ≤ term T z i := mul_nonneg (T.positive i).le (sq_nonneg _)
      rw [ite_eq_left hij]
      by_cases eq : i = j
      · subst i; rw [ite_eq_left rfl]; linarith
      · rw [ite_eq_right eq]; linarith
    · have hj : j < i := lt_of_not_ge hij
      have e : term T y i = term T z i := by
        rw [term, term, show y i = z i from keep i hj,
          T.suffix i y z (fun a ha => keep a (hj.trans ha))]
      rw [e, ite_eq_right hj.ne', ite_eq_right hij, sub_self, mul_zero, add_zero]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ j)] at sum
  unfold prefixWeight
  linarith only [hmin, sum]

theorem tight_coordinate (rep : Represents T B t) {z : Coeff n} (hz : Closest B t z) (j : Fin n) :
    |z j - round (T.center j z)| ≤ (2:ℤ)^(j.val/2) := by
  apply window _ _ _ _
  · rw [abs_sub_comm]
    exact abs_sub_round _
  · have h := (prefix_energy T B t rep hz j).trans (geometric_prefix T j)
    rw [term, ← mul_assoc, mul_right_comm, mul_le_mul_iff_left₀ (T.positive j)] at h
    exact h

def localRadius (j : ℕ) := 2^(j/2)

theorem solve_tight (rep : Represents T B t) :
    (enumerateWith T localRadius n 0).length =
      (∏ j ∈ Finset.range n, (2*2^(j/2) + 1)) ∧
    (∀ z, Closest B t z → z ∈ enumerateWith T localRadius n 0) ∧
    ∃ a, solveWith T B t localRadius = some a ∧ Closest B t a := by
  apply solve_with T B t localRadius
  intro z hz j
  simpa only [localRadius, Nat.cast_pow, Nat.cast_ofNat] using tight_coordinate T B t rep hz j

end CVP.SmallRank
