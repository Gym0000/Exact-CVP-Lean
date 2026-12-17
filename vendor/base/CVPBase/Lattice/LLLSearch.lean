/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.GSCache
public import CVPBase.Lattice.ReductionCriteria

/-!
# First adjacent Lovász failure

Search adjacent columns from left to right at parameter 3/4, using a single
Gram–Schmidt cache. Equality passes the test. The search and its specification
apply to dependent columns as well, including zero directions.
-/

public section

namespace CVPBase

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- Check at most the given number of adjacent pairs, starting at the given left index. -/
private def lovaszScan (c : GSCache A) : ℕ → ℕ → Option (Fin n × Fin n)
  | 0, _ => none
  | r + 1, k =>
    if h : k + 1 < n then
      let i : Fin n := ⟨k, Nat.lt_of_succ_lt h⟩
      let j : Fin n := ⟨k + 1, h⟩
      let x := c.lengths[i]
      if c.lengths[j] + c.coeff i j ^ 2 * x < (3 / 4 : ℚ) * x then
        some (i, j)
      else lovaszScan c r (k + 1)
    else none

/-- Return the first adjacent pair strictly failing the Lovász test at 3/4, if any. -/
def firstLovaszFailure : Option (Fin n × Fin n) :=
  let c := gsCache A
  lovaszScan A c (n - 1) 0

/-- A scan starting at `k` certifies every pair in the suffix up to its first failure. -/
private def LovaszScanSpec (k : ℕ) : Option (Fin n × Fin n) → Prop
  | none => ∀ a b : Fin n, b.val = a.val + 1 → k ≤ a.val →
      (3 / 4 : ℚ) * gsLengthSq A a ≤ gsLengthSq A b + gsCoeff A a b ^ 2 * gsLengthSq A a
  | some (i, j) =>
    k ≤ i.val ∧ j.val = i.val + 1 ∧
    gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i < (3 / 4 : ℚ) * gsLengthSq A i ∧
    ∀ a b : Fin n, b.val = a.val + 1 → k ≤ a.val → a < i →
      (3 / 4 : ℚ) * gsLengthSq A a ≤ gsLengthSq A b + gsCoeff A a b ^ 2 * gsLengthSq A a

/-- With enough steps to reach the last column, the scan covers the entire suffix. -/
private theorem lovaszScan_spec (r k : ℕ) (hr : n ≤ k + r + 1) :
    LovaszScanSpec A k (lovaszScan A (gsCache A) r k) := by
  induction r generalizing k with
  | zero =>
    rw [lovaszScan, LovaszScanSpec]
    intro a b hab ha
    omega
  | succ r ih =>
    rw [lovaszScan]
    by_cases hk : k + 1 < n
    · let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      let j : Fin n := ⟨k + 1, hk⟩
      have hij : i < j := Nat.lt_succ_self k
      simp only [dite_eq_left hk, gsCache_length A]
      rw [gsCache_coeff A i j, ite_eq_left hij]
      split
      · rename_i hfail
        rw [LovaszScanSpec]
        refine ⟨le_rfl, rfl, hfail, ?_⟩
        intro a b hab ha hai
        exact (not_lt_of_ge ha hai).elim
      · rename_i hpass
        have here (a b : Fin n) (hab : b.val = a.val + 1) (ha : a.val = k) :
            (3 / 4 : ℚ) * gsLengthSq A a ≤
              gsLengthSq A b + gsCoeff A a b ^ 2 * gsLengthSq A a := by
          have ha' : a = i := Fin.ext ha
          have hb' : b = j := Fin.ext (hab.trans (congrArg Nat.succ ha))
          rw [ha', hb']
          exact le_of_not_gt hpass
        have hnext := ih (k + 1) (by omega)
        generalize lovaszScan A (gsCache A) r (k + 1) = result at hnext ⊢
        rcases result with _ | ⟨u, v⟩
        · rw [LovaszScanSpec] at hnext ⊢
          intro a b hab ha
          by_cases he : a.val = k
          · exact here a b hab he
          · exact hnext a b hab (by omega)
        · rw [LovaszScanSpec] at hnext ⊢
          obtain ⟨hu, huv, hfail, hearlier⟩ := hnext
          refine ⟨by omega, huv, hfail, ?_⟩
          intro a b hab ha hau
          by_cases he : a.val = k
          · exact here a b hab he
          · exact hearlier a b hab (by omega) hau
    · rw [dite_eq_right hk, LovaszScanSpec]
      intro a b hab ha
      omega

/-- The initial step count covers all adjacent pairs, even when there are none. -/
private theorem firstLovaszFailure_scanSpec : LovaszScanSpec A 0 (firstLovaszFailure A) :=
  lovaszScan_spec A (n - 1) 0 (by omega)

/-- The search returns no pair exactly when every adjacent Lovász inequality holds. -/
theorem firstLovaszFailure_eq_none_iff :
    firstLovaszFailure A = none ↔ LovaszCondition A (3 / 4) := by
  have hs := firstLovaszFailure_scanSpec A
  constructor
  · intro h
    rw [h, LovaszScanSpec] at hs
    exact fun a b hab => hs a b hab (Nat.zero_le _)
  · intro hl
    cases h : firstLovaszFailure A with
    | none => rfl
    | some p =>
      obtain ⟨i, j⟩ := p
      rw [h, LovaszScanSpec] at hs
      exact (not_lt_of_ge (hl i j hs.2.1) hs.2.2.1).elim

/-- The returned pair is adjacent and strictly fails, and every earlier pair passes. -/
theorem firstLovaszFailure_spec {i j : Fin n} (h : firstLovaszFailure A = some (i, j)) :
    j.val = i.val + 1 ∧
    gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i < (3 / 4 : ℚ) * gsLengthSq A i ∧
    ∀ a b : Fin n, b.val = a.val + 1 → a < i →
      (3 / 4 : ℚ) * gsLengthSq A a ≤ gsLengthSq A b + gsCoeff A a b ^ 2 * gsLengthSq A a := by
  have hs := firstLovaszFailure_scanSpec A
  rw [h, LovaszScanSpec] at hs
  obtain ⟨_, hij, hfail, hearlier⟩ := hs
  exact ⟨hij, hfail, fun a b hab => hearlier a b hab (Nat.zero_le _)⟩

end CVPBase
