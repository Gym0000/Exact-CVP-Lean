module

public import CvprVendor.GDD26.WordRAM

@[expose] public section


/-!
# GDD26: uniform integers with a finite budget

## Modelling notes

This is a distribution-level formalization of Lemma C.1. Natural numbers `Fin m`
represent `{0, …, m - 1}`, and `none` represents `TIMEOUT`. Independent random draws
are expressed by `PMF.bind`. The budget is a natural number, including zero; a
conditional output law is asserted only when the acceptance event has positive
probability. Work is accounted for by the deterministic number of consumed fair
bits, rather than by compiling the sampler to a word-RAM instruction sequence.
The coupling completes a timeout with an independent exact uniform draw; it is
the distribution-level counterpart of continuing the exact rejection procedure.
For `m = 1`, the bit width is zero, so any positive trial budget returns zero
without coins. As an explicit extension, a zero trial budget returns `TIMEOUT`,
even for this singleton. For rational or real arguments, the paper's `clog2 x`
is represented by `Nat.clog 2 ⌈x⌉₊`. For adaptive composition we formalize
averaging over histories and a finite union bound on a common transcript space.
We do not model the full oracle machine and its encoding/space caps in Lemma C.2.
-/

noncomputable section

namespace CvprFasterSVP.GDD26

open scoped ENNReal
open MeasureTheory

/-- The uniform law on a nonempty initial segment of the natural numbers. -/
def uniformFin (m : ℕ) (hm : 0 < m) : PMF (Fin m) :=
  PMF.ofFintype (fun _ => (m : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (by simp))

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
The exact reference law gives each integer mass `1/m`. -/
@[simp] theorem uniformFin_apply (m : ℕ) (hm : 0 < m) (a : Fin m) :
    uniformFin m hm a = (m : ℝ≥0∞)⁻¹ := rfl

/-- `k` independent instances of the word RAM's fair coin. -/
def bitStrings (k : ℕ) : PMF (Fin k → Bool) :=
  PMF.ofFintype (fun b => ∏ i, WordRAM.coin (b i)) (by
    rw [← Fintype.prod_sum]
    simp [WordRAM.coin, ENNReal.mul_inv_cancel])

/-- Read a bit string as a binary integer. -/
def bitValueEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.piCongrRight (fun _ => finTwoEquiv.symm)).trans finFunctionFinEquiv

/-- The integer obtained from `k` independent fair bits. -/
def bitsUniform (k : ℕ) : PMF (Fin (2 ^ k)) :=
  (bitStrings k).map (bitValueEquiv k)

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
Reading bit strings uses a bijection, so a point has exactly one preimage. -/
theorem map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (x : β) :
    p.map e x = p (e.symm x) := by
  classical
  rw [PMF.map_apply]
  simpa using (e.symm.tsum_eq (fun a => if x = e a then p a else 0)).symm

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
Each of the `2^k` bit patterns has the same mass. -/
@[simp] theorem bitsUniform_apply (k : ℕ) (a : Fin (2 ^ k)) :
    bitsUniform k a = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [bitsUniform, map_equiv_apply]
  simp [bitStrings, WordRAM.coin, ENNReal.inv_pow]

/-- Accept precisely those bit strings whose integer value is below `m`. -/
def acceptBits (m : ℕ) {k : ℕ} (a : Fin (2 ^ k)) : Option (Fin m) :=
  if h : a.val < m then some ⟨a.val, h⟩ else none

/-- One rejection trial, using `k` fresh fair bits. -/
def rejectionTrial (m k : ℕ) : PMF (Option (Fin m)) :=
  (bitsUniform k).map (acceptBits m)

/-- At most `R` trials, returning `none` exactly when every trial rejects. -/
def cappedReject (m k : ℕ) : ℕ → PMF (Option (Fin m))
  | 0 => PMF.pure none
  | R + 1 => (rejectionTrial m k).bind fun a =>
      match a with
      | none => cappedReject m k R
      | some x => PMF.pure (some x)

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
An accepted integer has exactly one preimage among the bit strings. -/
theorem rejectionTrial_some (m k : ℕ) (hm : m ≤ 2 ^ k) (a : Fin m) :
    rejectionTrial m k (some a) = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let b : Fin (2 ^ k) := ⟨a.val, a.isLt.trans_le hm⟩
  rw [rejectionTrial, PMF.map_apply, tsum_eq_single b]
  · simp [b, acceptBits, a.isLt]
  · intro c hc
    have hne : some a ≠ acceptBits m c := by
      intro h
      unfold acceptBits at h
      split_ifs at h with hcm
      · have hv : a.val = c.val := congrArg Fin.val (Option.some.inj h)
        exact hc (Fin.ext hv.symm)
    simp [hne]

/-- Lemma C.1: "Capping
this procedure after R trials and returning TIMEOUT on exhaustion changes the complete transcript
by probability at most 2−R in a coupling to the exact procedure."
Failure requires rejection in every independent trial. -/
theorem cappedReject_none (m k R : ℕ) :
    cappedReject m k R none = (rejectionTrial m k none) ^ R := by
  classical
  induction R with
  | zero => simp [cappedReject]
  | succ R ih =>
    simp only [cappedReject, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
    simp [PMF.pure_apply, ih, pow_succ, mul_comm]

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
Repetition preserves equality of the accepted point masses. -/
theorem cappedReject_some_eq (m k R : ℕ) (hm : m ≤ 2 ^ k) (a b : Fin m) :
    cappedReject m k R (some a) = cappedReject m k R (some b) := by
  classical
  induction R with
  | zero => simp [cappedReject, PMF.pure_apply]
  | succ R ih =>
    simp only [cappedReject, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
    simp only [PMF.pure_apply, Option.some.injEq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [ih, rejectionTrial_some m k hm a, rejectionTrial_some m k hm b]

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
The binary reading is little endian. -/
theorem bitValueEquiv_val (k : ℕ) (b : Fin k → Bool) :
    (bitValueEquiv k b : ℕ) = ∑ i, (if b i then 1 else 0) * 2 ^ (i : ℕ) := by
  simp [bitValueEquiv]
  congr 1
  funext i
  cases b i <;> simp [finTwoEquiv]

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
The ceiling logarithm gives a bit range smaller than `2m`. -/
theorem rejection_bit_range (m : ℕ) (hm : 1 ≤ m) :
    m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m < 2 * m := by
  refine ⟨Nat.le_pow_clog (by decide) m, ?_⟩
  rcases eq_or_lt_of_le hm with h | h
  · subst m
    norm_num
  · have hp := Nat.pow_pred_clog_lt_self 2 h
    have he : Nat.clog 2 m = (Nat.clog 2 m).pred + 1 :=
      (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h)).symm
    rw [he, pow_succ]
    omega

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
Equal accepted masses are the uniform law times the probability of acceptance. -/
theorem equal_accepted_mass {m : ℕ} (hm : 0 < m)
    (p : PMF (Option (Fin m))) (heq : ∀ a b, p (some a) = p (some b)) (a : Fin m) :
    (p (some a)).toReal = (1 - (p none).toReal) * (m : ℝ)⁻¹ := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)] at h
  simp only [Fintype.sum_option, ENNReal.toReal_one] at h
  have hc : ∑ b : Fin m, (p (some b)).toReal = m * (p (some a)).toReal := by
    simp_rw [heq _ a]
    simp
  rw [hc] at h
  apply (eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast hm.ne')).2
  linarith

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
Each trial fails with probability strictly below one half, including `m = 1`. -/
theorem rejectionTrial_failure_lt_half (m : ℕ) (hm : 0 < m) :
    (rejectionTrial m (Nat.clog 2 m) none).toReal < (2 : ℝ)⁻¹ := by
  let k := Nat.clog 2 m
  let p := rejectionTrial m k
  have hmass : ∀ a, p (some a) = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ :=
    rejectionTrial_some m k (rejection_bit_range m hm).1
  have h := congrArg ENNReal.toReal p.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)] at h
  simp only [Fintype.sum_option, ENNReal.toReal_one] at h
  simp_rw [hmass, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hbR : ((2 ^ k : ℕ) : ℝ) < 2 * (m : ℝ) := by
    exact_mod_cast (rejection_bit_range m hm).2
  have : (2 : ℝ)⁻¹ < (m : ℝ) * (((2 ^ k : ℕ) : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  linarith

/-- Lemma C.1: "Capping
this procedure after R trials and returning TIMEOUT on exhaustion changes the complete transcript
by probability at most 2−R in a coupling to the exact procedure."
The probability of exhausting the cap is at most `2⁻ᴿ`. -/
theorem cappedReject_failure_le (m R : ℕ) (hm : 0 < m) :
    (cappedReject m (Nat.clog 2 m) R none).toReal ≤ ((2 : ℝ)⁻¹) ^ R := by
  rw [cappedReject_none, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (rejectionTrial_failure_lt_half m hm).le R

/-- Lemma C.1: "For an integer m ≥ 1, an exact uniform draw
from {0, . . . , m − 1} uses rejection from k = ⌈log2 m⌉ fresh bits, accepting values below m."
The accepted mass factors into acceptance probability and the exact uniform law. -/
theorem cappedReject_some_mass (m k R : ℕ) (hm : 0 < m) (hk : m ≤ 2 ^ k) (a : Fin m) :
    (cappedReject m k R (some a)).toReal =
      (1 - (cappedReject m k R none).toReal) * (m : ℝ)⁻¹ :=
  equal_accepted_mass hm _ (cappedReject_some_eq m k R hk) a

end CvprFasterSVP.GDD26
