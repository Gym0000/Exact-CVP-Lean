module

public import GDD.Alg.Exact.NumericNormalize
public import GDD.Alg.Exact.NumericLogMeter

/-! Integer bit length, binary range reduction and a complete metered rational
logarithm. The exact output is the same partial sum used by the grid test. -/
@[expose] public section
namespace GDD.Alg.Exact.Numeric

def lengthRun (m : ℕ) : Eval ℕ :=
  if h : m = 0 then ⟨0,1,1,2⟩ else
    let u := lengthRun (m/2)
    ⟨u.out+1,max m.size (max u.bits (u.out+1).size),max 1 u.slots,u.ops+3⟩
termination_by m
decreasing_by omega

theorem length_step {m : ℕ} (h : m ≠ 0) : m.size = (m/2).size+1 := by
  have ne : Nat.bit m.bodd m.div2 ≠ 0 := by simpa using h
  have eq := Nat.size_bit ne
  rw [Nat.bit_bodd_div2] at eq
  exact eq

theorem lengthRun_spec (m : ℕ) : (lengthRun m).out = m.size ∧
    (lengthRun m).bits ≤ max 1 m.size ∧ (lengthRun m).slots ≤ 1 ∧ (lengthRun m).ops = 3*m.size+2 := by
  rw [lengthRun]
  split
  · rename_i h; subst m; decide
  · rename_i h
    obtain ⟨eq,wi,sl,op⟩ := lengthRun_spec (m/2)
    have step := length_step h
    have small := size_self ((m/2).size+1)
    dsimp only; rw [eq]; omega
termination_by m
decreasing_by omega

theorem size_pred_log (m : ℕ) : m.size-1 = Nat.log 2 m := by
  by_cases zero : m = 0
  · simp [zero]
  · have low := Nat.lt_size.mpr (Nat.pow_log_le_self 2 zero)
    have high := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
    omega

def logNatRun (m t : ℕ) : Eval Frac :=
  let l := lengthRun m
  let k := l.out-1
  let d := lengthRun k
  let p := t+1+d.out
  let two : Frac := ⟨2,1,by decide⟩
  let y := mul (integer m) (reciprocal (power two k))
  let run := add (mul (integer k) (logEval (integer 2) p)) (logEval y (t+1))
  ⟨run.out,max l.bits (max d.bits (max p.size run.bits)),max l.slots (max (1+d.slots) (3+run.slots)),
    l.ops+1+d.ops+3+run.ops⟩

theorem logNatRun_val (m t : ℕ) : (logNatRun m t).out.val = logNatA m t := by
  simp only [logNatRun,add_val,mul_val,integer_val,logEval_val,reciprocal_val,power_val,
    (lengthRun_spec _).1,size_pred_log,logNatA,addA,scaleA,logSeriesA]
  simp [Frac.val,div_eq_mul_inv]

def natLogCap (w t : ℕ) :=
  let p := t+1+w
  let arg := 20*(w+1)+20
  2*logPrice arg p+10*w+40+t

theorem natLogCap_mono {u w s t} (hw : u ≤ w) (ht : s ≤ t) : natLogCap u s ≤ natLogCap w t := by
  dsimp only [natLogCap]; gcongr; apply logPrice_mono <;> omega

theorem logNatRun_bound {m w} (hm : m.size ≤ w) (t : ℕ) : FitsQ (logNatRun m t) (natLogCap w t) := by
  let k := (lengthRun m).out-1
  let p := t+1+(lengthRun k).out
  have ⟨eq₁,mb,ms,mc⟩ := lengthRun_spec m
  have ⟨eq₂,kb,ks,kc⟩ := lengthRun_spec k
  have hk : k ≤ w := by dsimp only [k]; omega
  have pk := (size_self k).trans hk
  have hp : p ≤ t+1+w := by dsimp only [p]; omega
  let two : Frac := ⟨2,1,by decide⟩
  let W := 20*(w+1)+20
  have base : FitsQ (read two) 2 := by unfold FitsQ Fits read Frac.width; decide
  have a := mul_fits (integer_fits (m:ℤ)) (reciprocal_fits (power_bound two base k))
  have room : (m:ℤ).natAbs.size+2+((k+1)*(2+8)+5)+4 ≤ W := by simp only [Int.natAbs_natCast]; dsimp [W]; omega
  let Q := logPrice W (t+1+w)
  have h₁ := (logEval_bound ((integer_fits 2).mono (by change 2+2 ≤ 20*(w+1)+20; omega : (2:ℤ).natAbs.size+2 ≤ W)) p).mono
    (logPrice_mono le_rfl hp)
  have h₂ := (logEval_bound (a.mono room) (t+1)).mono (logPrice_mono le_rfl (by omega : t+1 ≤ t+1+w))
  have h := add_fits (mul_fits (integer_fits (k:ℤ)) h₁) h₂
  rcases h with ⟨⟨wb,sl,op⟩,value⟩
  have width := size_self p
  simp only [Int.natAbs_natCast] at wb sl op value
  change FitsQ ⟨_,max (lengthRun m).bits (max (lengthRun k).bits (max p.size _)),
    max (lengthRun m).slots (max (1+(lengthRun k).slots) (3+_)),(lengthRun m).ops+1+(lengthRun k).ops+3+_⟩ _
  simp only [FitsQ,Fits,natLogCap]
  dsimp only [W,k,p,two] at *
  omega

def logRatRun (q : ℚ) (t : ℕ) : Eval Frac :=
  let u := add (logNatRun q.num.natAbs (t+1)) (neg (logNatRun q.den (t+1)))
  ⟨u.out,max (t+1).size (max (max q.num.natAbs.size q.den.size) u.bits),
    max 3 (1+u.slots),u.ops+4⟩

theorem logRatRun_val (q : ℚ) (t : ℕ) : (logRatRun q t).out.val = logA q t := by
  simp [logRatRun,logA,addA,negA,logNatRun_val]

def ratLogCap (w t : ℕ) := 2*natLogCap w (t+1)+w+t+12

theorem logRatRun_bound (q : ℚ) (w t : ℕ) (hn : q.num.natAbs.size ≤ w) (hd : q.den.size ≤ w) :
    FitsQ (logRatRun q t) (ratLogCap w t) := by
  obtain ⟨⟨_,_,_⟩,_⟩ := add_fits (logNatRun_bound hn (t+1)) (neg_fits (logNatRun_bound hd (t+1)))
  have := size_self (t+1)
  simp only [FitsQ,Fits,logRatRun,ratLogCap]
  omega

end GDD.Alg.Exact.Numeric
