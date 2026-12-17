module

public import GDD.Alg.Exact.NumericMachin
public import GDD.Alg.Exact.NumericFraction
public import GDD.Alg.Exact.NumericLog

/-! Integer implementation of the positive odd logarithm series. All numerator
and denominator products, including the sums before cancellation, are observed. -/
@[expose] public section
namespace GDD.Alg.Exact.Numeric

def logTerm (z : Frac) (i : ℕ) : Eval Frac :=
  let d := 2*i+1
  let v := mul (power z d) (read (unitFrac d (by omega)))
  ⟨v.out,max d.size (max 2 v.bits),max 2 (1+v.slots),v.ops+3⟩

@[simp] theorem logTerm_val (z : Frac) (i : ℕ) :
    (logTerm z i).out.val = z.val^(2*i+1)/((2*i+1:ℕ):ℚ) := by
  simp only [logTerm,mul_val,power_val,read_val]
  simp [unitFrac,Frac.val,div_eq_mul_inv]

theorem logTerm_bound (z : Frac) (i w : ℕ) (hw : z.width ≤ w) :
    FitsQ (logTerm z i) ((2*i+4)*(w+18)) := by
  have p := power_bound z (read_fits _ (w+2) (by omega) (by omega)) (2*i+1)
  have d := size_self (2*i+1)
  have r : FitsQ (read (unitFrac (2*i+1) (by omega))) (2*i+3) :=
    read_fits _ _ (by simp [unitFrac,Frac.width]; omega) (by omega)
  have ⟨⟨_,_,_⟩,_⟩ := mul_fits p r
  have big : (2*i+1+1)*(w+2+8)+(2*i+3)+4+3 ≤ (2*i+4)*(w+18) := by
    nlinarith only [Nat.zero_le i,Nat.zero_le w]
  have room : 2*i+3 ≤ (2*i+4)*(w+18) :=
    (by omega : 2*i+3 ≤ 2*i+4).trans (Nat.le_mul_of_pos_right _ (by omega))
  simp only [logTerm,FitsQ,Fits]
  omega

def logSum (z : Frac) : ℕ → Eval Frac
  | 0 => frame 0 (integer 0)
  | i+1 => frame (i+1) (add (logSum z i) (logTerm z i))

@[simp] theorem logSum_val (z : Frac) (t : ℕ) : (logSum z t).out.val =
    ∑ i ∈ Finset.range t, z.val^(2*i+1)/((2*i+1:ℕ):ℚ) := by
  induction t with
  | zero => simp [logSum]
  | succ i ih => simp [logSum,ih,Finset.sum_range_succ]

theorem logSum_bound (z : Frac) (t w : ℕ) (hw : z.width ≤ w) :
    FitsQ (logSum z t) ((t+2)^2*(w+24)) := by
  induction t with
  | zero => apply (frame_fitsQ (integer_fits 0) (by decide)).mono; simp
  | succ i ih =>
    have add := add_fits ih (logTerm_bound z i w hw)
    have room : (i+1).size ≤ (i+2)^2*(w+24)+(2*i+4)*(w+18)+4 := by
      have := size_self (i+1)
      have := Nat.le_mul_of_pos_right (2*i+4) (by omega : 0 < w+18)
      omega
    exact (frame_fitsQ add room).mono (by
      nlinarith only [Nat.zero_le i,Nat.zero_le w,Nat.zero_le (i*w)])

def ratio (y : Eval Frac) :=
  mul (add y (integer (-1))) (reciprocal (add y (integer 1)))

def logEval (y : Eval Frac) (t : ℕ) :=
  keep (ratio y) fun z => mul (integer 2) (logSum z t)

theorem logEval_val (y : Eval Frac) (t : ℕ) :
    (logEval y t).out.val = GDD.FiniteCode.BM.logSeries t y.out.val := by
  simp [logEval,ratio,keep,logSum_val,GDD.FiniteCode.BM.logSeries,sub_eq_add_neg,div_eq_mul_inv]

def logPrice (w t : ℕ) := (t+2)^2*(2*w+47)+2*w+40

theorem logPrice_mono {u w s t} (hw : u ≤ w) (ht : s ≤ t) : logPrice u s ≤ logPrice w t := by
  unfold logPrice; gcongr

theorem logEval_bound {y w} (hw : FitsQ y w) (t : ℕ) : FitsQ (logEval y t) (logPrice w t) := by
  have r := mul_fits (add_fits hw (integer_fits (-1))) (reciprocal_fits (add_fits hw (integer_fits 1)))
  have rr : FitsQ (ratio y) (2*w+23) := r.mono (by norm_num; omega)
  have sum := logSum_bound (ratio y).out t (2*w+23) rr.2
  have z := mul_fits (integer_fits 2) sum
  have op := keep_fits rr (f := fun v => mul (integer 2) (logSum v t)) z.1
  have two : (2 : ℤ).natAbs.size = 2 := by decide
  rw [two] at op z
  constructor
  · apply op.mono
    unfold logPrice
    rw [show 2*w+23+24=2*w+47 by omega]; omega
  · apply z.2.trans
    unfold logPrice; rw [show 2*w+23+24=2*w+47 by omega]; omega

end GDD.Alg.Exact.Numeric
