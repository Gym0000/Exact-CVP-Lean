module

public import GDD.FiniteCode.BM.Log
public import GDD.Coins.Threshold
public import GDD.External.Pi.Machin
public import Mathlib.Data.Nat.Size

/-! Absolute dyadic errors for rational linear combinations of π and logarithms.
Binary normalization reduces every positive integer operand to [1,2]. -/

@[expose] public section
namespace GDD.Alg.Exact.Numeric
open GDD.Coins
open GDD.FiniteCode.BM (logSeries)

abbrev Approx := ℕ → ℚ
def Approximates (f : Approx) (v : ℝ) := ∀ t, |(f t : ℝ)-v| ≤ dyadicStep t
theorem Approximates.congr_target {f x y} (h : Approximates f x) (eq : y = x) :
    Approximates f y := eq ▸ h
def constA (q : ℚ) : Approx := fun _ => q
def addA (f g : Approx) : Approx := fun t => f (t+1)+g (t+1)
def negA (f : Approx) : Approx := fun t => -f t
def scaleA (q : ℚ) (f : Approx) : Approx := fun t => q*f (t+q.num.natAbs.size)
def piA : Approx := GDD.External.Pi.lo

theorem constA_ok (q : ℚ) : Approximates (constA q) q := by
  intro t; simp [constA,dyadicStep]

theorem addA_ok {f g x y} (hf : Approximates f x) (hg : Approximates g y) :
    Approximates (addA f g) (x+y) := by
  intro t
  rw [addA,Rat.cast_add,add_sub_add_comm]
  apply (abs_add_le ..).trans
  have := add_le_add (hf (t+1)) (hg (t+1))
  apply this.trans
  simp only [dyadicStep,pow_succ,mul_inv_rev]
  ring_nf; exact le_rfl

theorem negA_ok {f x} (h : Approximates f x) : Approximates (negA f) (-x) := by
  intro t; rw [negA,Rat.cast_neg,neg_sub_neg,abs_sub_comm]; exact h t

theorem scaleA_ok {f x} (q : ℚ) (h : Approximates f x) : Approximates (scaleA q f) (q*x) := by
  intro t
  let L := q.num.natAbs.size
  have norm : |(q : ℝ)| ≤ 2^L := by
    have den : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have num : (q.num.natAbs : ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_size_self q.num.natAbs).le
    have eq : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [eq,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den), ← Int.cast_abs,← Int.natCast_natAbs]
    exact (div_le_self (by positivity) den).trans (by simpa using num)
  rw [scaleA,Rat.cast_mul,← mul_sub,abs_mul]
  apply (mul_le_mul norm (h (t+L)) (abs_nonneg _) (by positivity)).trans
  simp only [dyadicStep,pow_add,mul_inv_rev]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem piA_ok : Approximates piA Real.pi := by
  intro t
  have ⟨lo,hi⟩ := GDD.External.Pi.machin_bounds t
  have h := Rat.cast_le (K := ℝ) |>.mpr (GDD.External.Pi.machin_width_le t)
  simp only [Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
  rw [piA,abs_of_nonpos (by linarith only [lo]),dyadicStep]
  rw [one_div,inv_pow] at h
  linarith only [hi,h]

def logSeriesA (y : ℚ) : Approx := fun t => logSeries t y

theorem logSeriesA_ok {y : ℚ} (hy : y ∈ Set.Icc 1 2) :
    Approximates (logSeriesA y) (Real.log y) := by
  intro t
  have h := GDD.FiniteCode.BM.logSeries_bounds t hy
  change |(logSeries t y : ℝ)-_| ≤ _
  rw [abs_of_nonpos (by linarith only [h.1])]
  have bound : Real.log (y : ℝ) - (logSeries t y : ℝ) ≤ dyadicStep t :=
    h.2.trans (GDD.FiniteCode.BM.logTail_le_step t)
  linarith only [bound]

def logNatA (m : ℕ) : Approx :=
  let k := Nat.log 2 m
  addA (scaleA k (logSeriesA 2)) (logSeriesA ((m : ℚ)/2^k))

theorem logNatA_ok (m : ℕ) (hm : 0 < m) : Approximates (logNatA m) (Real.log m) := by
  let k := Nat.log 2 m
  have low := Nat.pow_log_le_self 2 hm.ne'
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hr : (m : ℚ)/2^k ∈ Set.Icc 1 2 := by
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℚ) < 2^k),one_mul]
      exact_mod_cast low
    · rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2^k),← pow_succ']
      exact_mod_cast high.le
  have h := addA_ok (scaleA_ok (k : ℚ) (logSeriesA_ok (y := 2) (by norm_num)))
    (logSeriesA_ok hr)
  change Approximates (addA _ _) _
  apply h.congr_target _
  simp [Real.log_div (by positivity : (m : ℝ) ≠ 0) (by positivity : (2 : ℝ)^k ≠ 0),Real.log_pow]

def logA (q : ℚ) : Approx := addA (logNatA q.num.natAbs) (negA (logNatA q.den))

theorem logA_ok {q : ℚ} (hq : 0 < q) : Approximates (logA q) (Real.log q) := by
  have hp := Rat.num_pos.mpr hq
  have h := addA_ok (logNatA_ok _ (Int.natAbs_pos.mpr hp.ne')) (negA_ok (logNatA_ok _ q.den_pos))
  change Approximates (addA _ _) _
  apply h.congr_target _
  have eq : (q : ℝ) = (q.num : ℝ)/q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [eq,Real.log_div (by exact_mod_cast hp.ne') (by exact_mod_cast q.den_ne_zero)]
  have same : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le]
  rw [same]
  ring

end GDD.Alg.Exact.Numeric
