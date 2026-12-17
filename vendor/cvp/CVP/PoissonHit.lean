module

public import CVP.PoissonCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An uncapped hit from two moments of marked root occurrences

First use a nonnegative pointwise square inequality and sum in ENNReal.
Only the two finite moment bounds and a probability are converted to
real numbers. This also permits an infinite support for the list law.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open PairMoments
open scoped ENNReal NNReal
variable {α : Type*}

def hits (good : α → Prop) [DecidablePred good] (xs : List α) : ℝ≥0∞ :=
  PairMoments.total xs (fun a => if good a then 1 else 0)

theorem hits_count (good : α → Prop) [DecidablePred good] (xs : List α) :
    hits good xs = (xs.countP (fun a => decide (good a)) : ℝ≥0∞) := by
  induction xs with
  | nil => simp [hits]
  | cons a xs ih =>
    rw [hits, total_cons, ← hits, ih, List.countP_cons, Nat.cast_add]
    by_cases h : good a <;> simp [h, add_comm]

private theorem finite_prob (p : PMF α) (H : Set α) : p.toOuterMeasure H ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact tsum_le_tsum (H.indicator_le_self p)

private theorem hit_indicator (p : PMF α) (H : Set α) :
    avg p (H.indicator (fun _ => 1)) = p.toOuterMeasure H := by
  rw [avg, PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro x
  by_cases h : x ∈ H
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

private theorem square_test {A B y : ℝ≥0∞} (ha : A ≠ ∞) (hb : B ≠ ∞) (hy : y ≠ ∞) :
    2 * A * B * y ≤ A ^ 2 * y ^ 2 + B ^ 2 := by
  have left : 2 * A * B * y ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha) hb) hy
  have right : A ^ 2 * y ^ 2 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ha) (ENNReal.pow_ne_top hy)
  apply (ENNReal.toReal_le_toReal left
    (ENNReal.add_ne_top.mpr ⟨right, ENNReal.pow_ne_top hb⟩)).mp
  rw [ENNReal.toReal_add right (ENNReal.pow_ne_top hb)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  linarith only [sq_nonneg (A.toReal * y.toReal - B.toReal)]

/-- A discrete second-moment inequality. Only a lower first moment and
an upper second moment are used, both for the same nonnegative variable. -/
theorem second_moment_hit (p : PMF α) (H : Set α) (Y : α → ℝ≥0∞)
    {A B : ℝ≥0∞} (ha : A ≠ ∞) (hb : B ≠ ∞) (hpos : 0 < B)
    (hy : ∀ x, Y x ≠ ∞) (hzero : ∀ x ∉ H, Y x = 0)
    (lo : A ≤ avg p Y) (hi : avg p (fun x => Y x ^ 2) ≤ B) :
    A.toReal ^ 2 ≤ B.toReal * (p.toOuterMeasure H).toReal := by
  have point (x : α) :
      2 * A * B * Y x ≤ A ^ 2 * Y x ^ 2 + B ^ 2 * H.indicator (fun _ => 1) x := by
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx, mul_one]
      exact square_test ha hb (hy x)
    · rw [hzero x hx, mul_zero]
      exact zero_le
  have h := avg_mono p point
  rw [avg_const_mul, avg_add, avg_const_mul, avg_const_mul, hit_indicator] at h
  have bound : 2 * A * B * A ≤ A ^ 2 * B + B ^ 2 * p.toOuterMeasure H :=
    (mul_le_mul_right lo _).trans (h.trans (add_le_add (mul_le_mul_right hi _) le_rfl))
  have h₁ : A ^ 2 * B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ha) hb
  have h₂ : B ^ 2 * p.toOuterMeasure H ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hb) (finite_prob _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) bound
  rw [ENNReal.toReal_add h₁ h₂] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow] at hreal
  apply (mul_le_mul_iff_right₀ (ENNReal.toReal_pos hpos.ne' hb)).mp
  linarith only [hreal]

/-- Uncapped part of the pairing lemma. Each success is counted once
per record occurrence, including repetitions of the same value. -/
theorem uncapped_hit (p : PMF (List α)) (good : α → Prop) [DecidablePred good]
    (l z q : ℝ≥0∞) (hz : 0 < z) (hlf : l ≠ ∞) (hzf : z ≠ ∞) (hqf : q ≠ ∞)
    (h₁ : l ^ 2 * z ≤ avg p (hits good))
    (h₂ : avg p (fun xs => hits good xs ^ 2) ≤ z ^ 2 + (1 + 2 * q) * z) :
    l.toReal ^ 4 * z.toReal / (1 + 2 * q.toReal + z.toReal) ≤
      (p.toOuterMeasure {xs | ∃ a ∈ xs, good a}).toReal := by
  have hl : l ^ 2 * z ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hlf) hzf
  have hq : 2 * q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hqf
  have hq' : (1 + 2 * q) * z ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hq⟩) hzf
  have hb : z ^ 2 + (1 + 2 * q) * z ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hzf, hq'⟩
  have hy (xs : List α) : hits good xs ≠ ∞ := by
    rw [hits_count]
    exact ENNReal.natCast_ne_top _
  have hzero (xs : List α) (hx : xs ∉ {xs | ∃ a ∈ xs, good a}) : hits good xs = 0 := by
    have hn : xs.countP (fun x => decide (good x)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hmem he
      exact hx ⟨x, hmem, of_decide_eq_true he⟩
    rw [hits_count, hn, Nat.cast_zero]
  have h := second_moment_hit p _ _ hl hb (by positivity) hy hzero h₁ h₂
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top hzf) hq'] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_add ENNReal.one_ne_top hq, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
  have pos := ENNReal.toReal_pos hz.ne' hzf
  apply (div_le_iff₀ (by positivity : 0 < 1 + 2 * q.toReal + z.toReal)).mpr
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [h]

/-- From moments on the uncapped *output law* to success with T input
records and a root budget of B. The input mean r is the entire tree's
rate. The total output mass bound is independent of the success set. -/
theorem capped_from_moments {m : ℕ} {κ : Type*} [DecidableEq κ]
    (R : PairStream.Rules α κ) (r : ℝ≥0) (p : PMF (PairStream.Record m α))
    (good : α → Prop) [DecidablePred good] (l z q : ℝ≥0∞)
    (hz : 0 < z) (hlf : l ≠ ∞) (hzf : z ≠ ∞) (hqf : q ≠ ∞)
    {T B : ℕ} (ht : 0 < T) (hb : 0 < B) (μ : α → ℝ≥0∞) (hfin : (∑' x, μ x) ≠ ∞) :
    let root := (stream r p).map (PairStream.outputs R)
    (∀ f, avg root (fun xs => PairMoments.total xs f) ≤ avg μ f) →
    l ^ 2 * z ≤ avg root (hits good) →
    avg root (fun xs => hits good xs ^ 2) ≤ z ^ 2 + (1 + 2 * q) * z →
    l.toReal ^ 4 * z.toReal / (1 + 2 * q.toReal + z.toReal) -
      (r : ℝ) / T - (∑' x, μ x).toReal / B ≤
      ((iid p T).toOuterMeasure {xs | ∃ x ∈ PairStream.capped R T B xs, good x}).toReal := by
  intro root up h₁ h₂
  have low := uncapped_hit root good l z q hz hlf hzf hqf h₁ h₂
  unfold root at low
  rw [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] at low
  have transfer := transfer_real R r p good ht hb hfin (root_mean R _ _ up)
  linarith only [low, transfer]

end CVP.Poisson
