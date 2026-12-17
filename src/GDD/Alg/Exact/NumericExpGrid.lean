module

public import GDD.Alg.Exact.NumericLog
public import GDD.Alg.Exact.Bisect
import GDD.External.Pi.Separation
import Mathlib.Tactic.Ring

/-! Integer bisection for a clamped exponential supplied in log space. Either
answer in an uncertain midpoint comparison is covered by the error proof. -/

@[expose] public section
namespace GDD.Alg.Exact.Numeric
open GDD.Coins

noncomputable def capExp (x : ℝ) := Real.exp (min x 0)

theorem capExp_eq (x : ℝ) : capExp x = min 1 (Real.exp x) := by
  cases le_total x 0 with
  | inl h => simp [capExp,min_eq_left h,min_eq_right (Real.exp_le_one_iff.mpr h)]
  | inr h => simp [capExp,min_eq_right h,min_eq_left (Real.one_le_exp_iff.mpr h)]

theorem capExp_le {x y d : ℝ} (h : x ≤ y+d) (hd : 0 ≤ d) : capExp x ≤ capExp y+d := by
  let a := min x 0
  let b := min y 0
  have ha : a ≤ b+d := by dsimp [a,b]; grind
  by_cases le : a ≤ b
  · exact (Real.exp_le_exp.mpr le).trans (le_add_of_nonneg_right hd)
  · have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    have eq : Real.exp a * Real.exp (b-a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
    rw [eq] at e
    have small := mul_le_of_le_one_left (sub_nonneg.mpr (le_of_not_ge le))
      (Real.exp_le_one_iff.mpr (min_le_right x 0))
    change Real.exp a ≤ Real.exp b+d
    change Real.exp a*(a-b) ≤ a-b at small
    nlinarith only [ha,small,e]

def gridWord (t : ℕ) (i : ℤ) : ℚ := (i : ℚ)/(2 : ℚ)^t

def gridTestA (f : Approx) (a : ℕ) (i : ℤ) : Bool :=
  let t := a+1
  if i ≤ 0 then true else if (2 : ℤ)^t ≤ i then false else
    decide (logA (gridWord t i) (a+2) ≤ f (a+2))

def gridIndex (f : Approx) (a : ℕ) : ℤ :=
  (bisect (gridTestA f a) (0,2^(a+1)) (a+1)).endpoints.1

def expGrid (f : Approx) (a : ℕ) := gridWord (a+1) (gridIndex f a)

theorem gridIndex_range (f : Approx) (a : ℕ) :
    0 ≤ gridIndex f a ∧ gridIndex f a ≤ 2^(a+1) := by
  let test := gridTestA f a
  let I : ℤ × ℤ := (0,2^(a+1))
  have h := bisect_mid_mem test I (a+1) (by dsimp [I]; positivity)
  exact ⟨h.1,h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩

theorem gridWord_mem {i : ℤ} {t : ℕ} (hl : 0 ≤ i) (hu : i ≤ 2^t) :
    gridWord t i ∈ Set.Icc 0 1 := by
  rw [gridWord]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hu)⟩

theorem expGrid_mem (f : Approx) (a : ℕ) : expGrid f a ∈ Set.Icc 0 1 :=
  gridWord_mem (gridIndex_range f a).1 (gridIndex_range f a).2

theorem expGrid_width (f : Approx) (a : ℕ) :
    (expGrid f a).num.natAbs.size ≤ a+2 ∧ (expGrid f a).den.size ≤ a+2 := by
  obtain ⟨hl,hu⟩ := gridIndex_range f a
  have den := Nat.two_pow_pos (a+1)
  have num : (gridIndex f a).natAbs ≤ 2^(a+1) := by
    have h : ((gridIndex f a).natAbs : ℤ) ≤ (2:ℤ)^(a+1) := (Int.natAbs_of_nonneg hl).trans_le hu
    exact_mod_cast h
  have h := GDD.External.Pi.heightLE_of_fraction den num (le_refl _)
  have he : ((gridIndex f a : ℚ) / ((2^(a+1) : ℕ) : ℚ)) = expGrid f a := by simp [expGrid,gridWord]
  rw [he] at h
  have more : (2:ℕ)^(a+1) < 2^(a+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨Nat.size_le.mpr (h.1.trans_lt more),Nat.size_le.mpr (h.2.trans_lt more)⟩

private theorem test_answers {f x} (hf : Approximates f x) (a : ℕ) (i : ℤ)
    (hi : 0 ≤ i) (hu : i ≤ 2^(a+1)) :
    let y := gridWord (a+1) i
    ((gridTestA f a i = true → (y : ℝ) ≤ capExp x+2*dyadicStep (a+2)) ∧
     (gridTestA f a i = false → capExp x ≤ (y : ℝ)+2*dyadicStep (a+2))) := by
  let y := gridWord (a+1) i
  have hδ : 0 ≤ dyadicStep (a+2) := by unfold dyadicStep; positivity
  by_cases hzero : i ≤ 0
  · have eq : i = 0 := by omega
    subst i
    simp [gridTestA,gridWord,capExp,add_nonneg (Real.exp_pos _).le (by linarith : 0 ≤ 2*dyadicStep (a+2))]
  by_cases hone : 2^(a+1) ≤ i
  · obtain rfl := hu.antisymm hone
    have lim : capExp x ≤ 1 := by rw [capExp_eq]; exact min_le_left .. 
    simp [gridTestA,hzero,gridWord,lim.trans (show (1:ℝ) ≤ 1+2*dyadicStep (a+2) by linarith)]
  have pos : 0 < y := by dsimp [y,gridWord]; exact div_pos (Int.cast_pos.mpr (by omega)) (by positivity)
  have pos' : (0 : ℝ) < y := Rat.cast_pos.mpr pos
  have top := Rat.cast_le (K := ℝ) |>.mpr (gridWord_mem hi hu).2
  have ey : capExp (Real.log y) = (y : ℝ) := by
    rw [capExp_eq, Real.exp_log pos',min_eq_right (by simpa [y] using top)]
  obtain ⟨l,r⟩ := abs_le.mp (logA_ok pos (a+2))
  obtain ⟨l',r'⟩ := abs_le.mp (hf (a+2))
  change (_ → (y : ℝ) ≤ _) ∧ (_ → _ ≤ (y : ℝ)+_)
  simp only [gridTestA,hzero,hone,ite_false,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro h
    have hr : (logA y (a+2) : ℝ) ≤ (f (a+2) : ℝ) := Rat.cast_le.mpr h
    rw [← ey]
    exact capExp_le (by linarith) (by linarith)
  · intro h
    have hr : (f (a+2) : ℝ) < (logA y (a+2) : ℝ) := Rat.cast_lt.mpr (lt_of_not_ge h)
    rw [← ey]
    exact capExp_le (by linarith) (by linarith)

theorem expGrid_accuracy {f x} (hf : Approximates f x) (a : ℕ) :
    |(expGrid f a : ℝ)-capExp x| ≤ dyadicStep a := by
  let t := a+1
  let test := gridTestA f a
  let I : ℤ × ℤ := (0,2^t)
  let J := (bisect test I t).endpoints
  have len : J.2-J.1 = 1 := by simpa [J,I] using bisect_length test I (e := t) (n := t) (by simp [I]) le_rfl
  have ok := bisect_mid_mem test I t (by dsimp [I]; positivity)
  have seen := bisect_bracket test I t (by simp [I,test,gridTestA])
    (by simp [I,test,t,gridTestA,not_le.mpr (show 0 < (2 : ℤ)^(a+1) by positivity)])
  obtain ⟨lo,hi⟩ := test_answers hf a J.1 ok.1 (ok.2.1.trans (ok.2.2.1.trans ok.2.2.2))
  have lower := lo seen.1
  have upper := (test_answers hf a J.2 (ok.1.trans (ok.2.1.trans ok.2.2.1)) ok.2.2.2).2 seen.2
  have gap : (gridWord t J.2 : ℝ) - (gridWord t J.1 : ℝ) = dyadicStep t := by
    have eq : (J.2 : ℝ) - (J.1 : ℝ) = 1 := by exact_mod_cast len
    simp [gridWord,dyadicStep,← sub_div,eq]
  have halves : dyadicStep t + 2*dyadicStep (a+2) = dyadicStep a := by
    simp only [t,dyadicStep,pow_succ,mul_inv_rev]; ring
  have nn : 0 ≤ dyadicStep t := by unfold dyadicStep; positivity
  change |(gridWord t J.1 : ℝ)-capExp x| ≤ _
  change (gridWord t J.1 : ℝ) ≤ _ at lower
  change capExp x ≤ (gridWord t J.2 : ℝ)+_ at upper
  rw [abs_le]
  constructor <;> linarith only [gap,lower,upper,halves,nn]

end GDD.Alg.Exact.Numeric
