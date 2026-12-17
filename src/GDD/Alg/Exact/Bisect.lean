module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer bisection on numerators. Only the specification reads rational endpoints. -/

public section

namespace GDD.Alg.Exact

@[expose] def bisectMid (I : ℤ × ℤ) : ℤ := (I.1 + I.2) / 2

@[expose] def bisectStep (test : ℤ → Bool) (I : ℤ × ℤ) : ℤ × ℤ :=
  let z := bisectMid I
  if test z then (z, I.2) else (I.1, z)

/-- Integer test for the rational radicand num/den on denominator D. -/
@[expose] def sqrtGridTest (D : ℕ) (num den z : ℤ) : Bool :=
  decide (z^2 * den ≤ num * (D : ℤ)^2)

theorem sqrtGridTest_iff {D : ℕ} (hD : 0 < D) {num den z : ℤ} (hd : 0 < den) :
    sqrtGridTest D num den z = true ↔ ((z : ℚ) / D)^2 ≤ (num : ℚ) / den := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [sqrtGridTest, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

theorem sqrtGridTest_exact_step (D : ℕ) (num den : ℤ) (I : ℤ × ℤ)
    (hit : (bisectMid I)^2 * den = num * (D : ℤ)^2) :
    bisectStep (sqrtGridTest D num den) I = (bisectMid I, I.2) := by
  simp [bisectStep, sqrtGridTest, hit]

structure BisectResult where
  endpoints : ℤ × ℤ
  comparisons : ℕ
  deriving DecidableEq

/-- One call of the midpoint test per successor, including on an exact hit. -/
@[expose] def bisect (test : ℤ → Bool) (I : ℤ × ℤ) : ℕ → BisectResult
  | 0 => ⟨I, 0⟩
  | n + 1 =>
    let prev := bisect test I n
    ⟨bisectStep test prev.endpoints, prev.comparisons + 1⟩

theorem bisect_comparisons (test : ℤ → Bool) (I : ℤ × ℤ) (n : ℕ) :
    (bisect test I n).comparisons = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- Bounds valid for odd gaps as well. Each step may take either half. -/
theorem bisect_length_bounds (test : ℤ → Bool) (I : ℤ × ℤ) (n : ℕ) {l u : ℤ}
    (hl : l * 2^n ≤ I.2 - I.1) (hu : I.2 - I.1 ≤ u * 2^n) :
    let J := (bisect test I n).endpoints
    l ≤ J.2 - J.1 ∧ J.2 - J.1 ≤ u := by
  induction n generalizing l u with
  | zero => simpa [bisect] using And.intro hl hu
  | succ n ih =>
    have scale (x : ℤ) : x * 2^(n+1) = (x*2) * 2^n := by rw [pow_succ]; ring
    rw [scale] at hl hu
    obtain ⟨hlo, hhi⟩ := ih hl hu
    dsimp only [bisect, bisectStep]
    split <;> dsimp only [bisectMid] <;> constructor <;> omega

/-- After each prefix of a power-of-two interval, the exact gap in numerators. -/
theorem bisect_length (test : ℤ → Bool) (I : ℤ × ℤ) {e n : ℕ}
    (hI : I.2 - I.1 = 2^e) (hn : n ≤ e) :
    let J := (bisect test I n).endpoints
    J.2 - J.1 = 2^(e-n) := by
  have h : I.2 - I.1 = 2^(e-n) * 2^n := by
    rw [← pow_add, Nat.sub_add_cancel hn, hI]
  obtain ⟨hl, hu⟩ := bisect_length_bounds test I n h.ge h.le
  exact le_antisymm hu hl

theorem bisect_mid_mem (test : ℤ → Bool) (I : ℤ × ℤ) (n : ℕ) (hI : I.1 ≤ I.2) :
    let J := (bisect test I n).endpoints
    I.1 ≤ J.1 ∧ J.1 ≤ bisectMid J ∧ bisectMid J ≤ J.2 ∧ J.2 ≤ I.2 := by
  induction n with
  | zero => dsimp [bisect, bisectMid]; omega
  | succ n ih =>
    obtain ⟨_, _, _, _⟩ := ih
    dsimp only [bisect, bisectStep]
    split <;> dsimp only [bisectMid] at * <;> omega

/-- A true lower sentinel and a false upper sentinel survive each test. -/
theorem bisect_bracket (test : ℤ → Bool) (I : ℤ × ℤ) (n : ℕ)
    (hl : test I.1 = true) (hu : test I.2 = false) :
    let J := (bisect test I n).endpoints
    test J.1 = true ∧ test J.2 = false := by
  induction n with
  | zero => exact ⟨hl, hu⟩
  | succ n ih =>
    dsimp only [bisect, bisectStep]
    split <;> simp_all

/-- A downward closed test and a bracket of width at most 2^n give a global maximum. -/
theorem bisect_max (test : ℤ → Bool) (I : ℤ × ℤ) (n : ℕ)
    (hl : test I.1 = true) (hu : test I.2 = false) (hI : I.1 ≤ I.2)
    (hgap : I.2 - I.1 ≤ 2^n)
    (down : ∀ {a b : ℤ}, a ≤ b → test b = true → test a = true) :
    IsGreatest {z : ℤ | test z = true} (bisect test I n).endpoints.1 := by
  obtain ⟨yes, no⟩ := bisect_bracket test I n hl hu
  obtain ⟨_, gap⟩ := bisect_length_bounds test I n (l := 0) (u := 1)
    (by simpa using sub_nonneg.mpr hI) (by simpa using hgap)
  refine ⟨yes, fun z hz ↦ ?_⟩
  by_contra! h
  have := down (a := (bisect test I n).endpoints.2) (b := z) (by omega) hz
  simp_all

@[expose] def readEndpoints (D : ℕ) (I : ℤ × ℤ) : ℚ × ℚ :=
  ((I.1 : ℚ) / D, (I.2 : ℚ) / D)

/-- One step of a specification that bisects in the rationals. -/
@[expose] def ratBisectStep (test : ℚ → Bool) (I : ℚ × ℚ) : ℚ × ℚ :=
  let m := (I.1 + I.2) / 2
  if test m then (m, I.2) else (I.1, m)

/-- Equality to both endpoints of any supplied rational recurrence, at every prefix.
The test agreement is needed only at points on the fixed denominator. -/
theorem bisect_endpoints (test : ℤ → Bool) (qtest : ℚ → Bool) (D : ℕ) (hD : 0 < D)
    (I : ℤ × ℤ) {e : ℕ} (hI : I.2 - I.1 = 2^e)
    (agree : ∀ z : ℤ, test z = qtest ((z : ℚ) / D))
    (spec : ℕ → ℚ × ℚ) (start : spec 0 = readEndpoints D I)
    (step : ∀ k, spec (k+1) = ratBisectStep qtest (spec k)) {n : ℕ} (hn : n ≤ e) :
    readEndpoints D (bisect test I n).endpoints = spec n := by
  induction n with
  | zero => exact start.symm
  | succ n ih =>
    let J := (bisect test I n).endpoints
    have gap : J.2 - J.1 = 2^(e-n) := bisect_length test I hI (by omega)
    rw [show e-n = (e-(n+1))+1 by omega, pow_succ] at gap
    have twice : 2 * bisectMid J = J.1 + J.2 := by unfold bisectMid; omega
    have twiceQ : 2 * (bisectMid J : ℚ) = (J.1 : ℚ) + J.2 := by exact_mod_cast twice
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have mid : (bisectMid J : ℚ) / D = ((J.1 : ℚ) / D + (J.2 : ℚ) / D) / 2 := by
      field_simp
      linarith
    rw [step, ← ih (by omega)]
    change readEndpoints D (bisectStep test J) = ratBisectStep qtest (readEndpoints D J)
    simp only [ratBisectStep, readEndpoints, ← mid, ← agree]
    cases h : test (bisectMid J) <;> simp [bisectStep, h]

end GDD.Alg.Exact
