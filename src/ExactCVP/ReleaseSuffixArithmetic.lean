import ExactCVP.ReleaseWeights
import ExactCVP.ReleaseCoin

/-!
# Computing the shifted exponents and integer numerators

The scan starts with the first score and visits the remaining rows once.
The rational operations use the supplied integer traces. A checked constructor
converts the reduced pair back to a rational for the public coin interface.
At precision zero the uncut coin is essential to retain unit mass at a minimum.
-/

namespace CVPRelease.Suffix

open GDD.Alg.Exact.Numeric
open scoped Real

variable {N : ℕ}

/-- Incorporate the remaining scores into a running minimum. -/
def minFrom (m : ℚ) : {n : ℕ} → (Fin n → ℚ) → ℚ
  | 0, _ => m
  | _ + 1, v =>
    let x := v Weights.Pure.first
    minFrom (if m ≤ x then m else x) (fun i => v i.succ)

/-- The only candidates for the minimum are entries of the given table. -/
def minimum : {n : ℕ} → (Fin n → ℚ) → 0 < n → ℚ
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | _ + 1, v, _ => minFrom (v Weights.Pure.first) (fun i => v i.succ)

theorem minFrom_spec (m : ℚ) (v : Fin N → ℚ) :
    minFrom m v ≤ m ∧ (∀ i, minFrom m v ≤ v i) ∧
      (minFrom m v = m ∨ ∃ i, minFrom m v = v i) := by
  induction N generalizing m with
  | zero => exact ⟨le_rfl, fun i => Fin.elim0 i, Or.inl rfl⟩
  | succ n ih =>
    let x := if m ≤ v Weights.Pure.first then m else v Weights.Pure.first
    have hx : x ≤ m ∧ x ≤ v Weights.Pure.first ∧ (x = m ∨ x = v Weights.Pure.first) := by
      unfold x
      split
      · exact ⟨le_rfl, by assumption, Or.inl rfl⟩
      · exact ⟨le_of_not_ge (by assumption), le_rfl, Or.inr rfl⟩
    obtain ⟨h, hall, he⟩ := ih x (fun i => v i.succ)
    rw [minFrom]
    refine ⟨h.trans hx.1, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact h.trans hx.2.1
      | succ j => exact hall j
    · rcases he with he | ⟨i, hi⟩
      · rcases hx.2.2 with hm | hv
        · exact Or.inl (he.trans hm)
        · exact Or.inr ⟨Weights.Pure.first, he.trans hv⟩
      · exact Or.inr ⟨i.succ, hi⟩

theorem minimum_spec (v : Fin N → ℚ) (hN : 0 < N) :
    (∀ i, minimum v hN ≤ v i) ∧ ∃ i, minimum v hN = v i := by
  cases N with
  | zero => exact (Nat.not_lt_zero _ hN).elim
  | succ n =>
    obtain ⟨h, hall, he⟩ := minFrom_spec (v Weights.Pure.first) (fun i => v i.succ)
    rw [minimum]
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact hall j
    · rcases he with he | ⟨i, hi⟩
      · exact ⟨Weights.Pure.first, he⟩
      · exact ⟨i.succ, hi⟩

theorem minimum_cast (v : Fin N → ℚ) (hN : 0 < N) :
    (minimum v hN : ℝ) = Weights.minScore hN (fun i => (v i : ℝ)) := by
  obtain ⟨hle, i, hi⟩ := minimum_spec v hN
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun j _ => Rat.cast_le.mpr (hle j)
  · rw [hi]
    exact Finset.inf'_le (fun j => (v j : ℝ)) (Finset.mem_univ i)

/-- Check the two representation invariants using integer decisions. Both
invalid cases are unreachable on the output of the reduction below. -/
def checkedRat (n : ℤ) (d : ℕ) : ℚ :=
  if hd : d = 0 then ⟨0, 1, by decide, by decide⟩
  else if hg : n.natAbs.gcd d = 1 then ⟨n, d, hd, hg⟩
  else ⟨0, 1, by decide, by decide⟩

theorem checkedRat_eq (x : ℚ) : checkedRat x.num x.den = x := by
  have hg : x.num.natAbs.gcd x.den = 1 := x.reduced
  rw [checkedRat, dite_eq_right x.den_nz, dite_eq_left hg]

/-- The unreduced signed fraction for (u - m) / q. -/
def differenceRun (u m q : ℚ) : Eval Frac :=
  Coin.Trace.times (Coin.Trace.plus (Coin.Trace.input u)
    (Coin.Trace.opposite (Coin.Trace.input m))) (Coin.Trace.invert (Coin.Trace.input q))

theorem differenceRun_eq (u m q : ℚ) :
    differenceRun u m q = mul (add (rat u) (neg (rat m))) (reciprocal (rat q)) := by
  simp only [differenceRun, Coin.Trace.times_eq, Coin.Trace.plus_eq, Coin.Trace.input_eq,
    Coin.Trace.opposite_eq, Coin.Trace.invert_eq]

theorem differenceRun_val (u m q : ℚ) : (differenceRun u m q).out.val = (u - m) / q := by
  simp [differenceRun_eq, sub_eq_add_neg, div_eq_mul_inv]

/-- Euclidean reduction produces the exact canonical words required by the coin. -/
def relativeRun (u m q : ℚ) : Eval (ℤ × ℕ) := Coin.Trace.reducePair (differenceRun u m q)

theorem relativeRun_out (u m q : ℚ) :
    (relativeRun u m q).out = (((u - m) / q).num, ((u - m) / q).den) := by
  simp only [relativeRun, Coin.Trace.reducePair_eq, Coin.Trace.words, canonical_eq,
    differenceRun_val]

/-- Compute a rational argument using only the three supplied rational inputs. -/
def relative (u m q : ℚ) : ℚ :=
  let x := (relativeRun u m q).out
  checkedRat x.1 x.2

theorem relative_eq (u m q : ℚ) : relative u m q = (u - m) / q := by
  rw [relative, relativeRun_out]
  exact checkedRat_eq _

/-- Use the cutoff at every positive precision. At zero precision the
cutoff would discard every nonnegative input, including the minimizer. -/
def coinRun (b : ℕ) (x : ℚ) : Eval ℕ :=
  if b = 0 then Coin.roundedRun b x else Coin.cutoffRun b x

theorem coinRun_cutoff {b : ℕ} (hb : 0 < b) (x : ℚ) :
    coinRun b x = Coin.cutoffRun b x := ite_eq_right hb.ne'

theorem coinRun_exact (b : ℕ) (x : ℚ) :
    (coinRun b x).out = G2.CVPBridge.roundedCoin b x := by
  unfold coinRun
  split
  · exact Coin.roundedRun_eq b x
  · exact Coin.cutoffRun_eq_of_pos (Nat.pos_of_ne_zero (by assumption)) x

theorem coinRun_zero (b : ℕ) : (coinRun b 0).out = 2 ^ b := by
  rw [coinRun_exact, ← Coin.roundedRun_eq, Coin.roundedRun_zero]

/-- One separately metered integer coin call on the shifted score. -/
def numerator (b : ℕ) (u m q : ℚ) : ℕ := (coinRun b (relative u m q)).out

theorem numerator_eq (b : ℕ) (u m q : ℚ) :
    numerator b u m q = G2.CVPBridge.roundedCoin b ((u - m) / q) := by
  rw [numerator, coinRun_exact, relative_eq]

theorem numerator_cutoff {b : ℕ} (hb : 0 < b) (u m q : ℚ) :
    numerator b u m q = (Coin.cutoffRun b ((u - m) / q)).out := by
  rw [numerator, coinRun_cutoff hb, relative_eq]

theorem numerator_at_min (b : ℕ) (m q : ℚ) : numerator b m m q = 2 ^ b := by
  rw [numerator, relative_eq, sub_self, zero_div, coinRun_zero]

theorem numerator_le (b : ℕ) (u m q : ℚ) : numerator b u m q ≤ 2 ^ b := by
  rw [numerator_eq, ← Coin.roundedRun_eq]
  exact (Coin.roundedRun_range _ _).1

theorem numerator_error (b : ℕ) {u m q : ℚ} (h : m ≤ u) (hq : 0 < q) :
    |(numerator b u m q : ℝ) / 2 ^ b - Real.exp (-π * (((u - m) / q : ℚ) : ℝ))| ≤
      1 / 2 ^ b := by
  rw [numerator_eq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, one_div_pow] using
    (G2.CVPBridge.roundedCoin_spec b (div_nonneg (sub_nonneg.mpr h) hq.le)).2

end CVPRelease.Suffix
