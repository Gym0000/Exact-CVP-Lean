module

public import GDD.Alg.Exact.NumericTrace
public import GDD.External.Pi.Machin
import Mathlib.Tactic.Ring

/-! Integer evaluations of both endpoints of the published Machin interval.
No fraction reduction, real number or separation constant occurs in the endpoint code. -/

@[expose] public section
namespace GDD.Alg.Exact.Numeric
open GDD.External.Pi

def power (x : Frac) : ℕ → Eval Frac
  | 0 => frame 0 (integer 1)
  | i+1 => frame (i+1) (mul (power x i) (read x))

@[simp] theorem power_val (x : Frac) (i : ℕ) : (power x i).out.val = x.val ^ i := by
  induction i with
  | zero => simp [power]
  | succ i ih => simp [power,ih,pow_succ]

theorem power_bound {b : ℕ} (x : Frac) (h : FitsQ (read x) b) (i : ℕ) :
    FitsQ (power x i) ((i+1)*(b+8)) := by
  induction i with
  | zero =>
    apply (frame_fitsQ (integer_fits 1) (by decide : Nat.size 0 ≤ _)).mono
    simp
  | succ i ih =>
    have hm := mul_fits ih h
    have hi : (i+1).size ≤ (i+1)*(b+8)+b+4 := by
      have := size_self (i+1)
      have := Nat.le_mul_of_pos_right (i+1) (show 0 < b+8 by omega)
      omega
    exact (frame_fitsQ hm hi).mono (by nlinarith only [Nat.zero_le b])

def unitFrac (c : ℕ) (hc : 0 < c) : Frac := ⟨1,c,hc⟩
def minusOne : Frac := ⟨-1,1,by decide⟩

/-- Form 2*i and 2*i+1 in the counter register. The odd integer supplies the
denominator and the exponent. The two powers are evaluated in separate frames. -/
def term (c : ℕ) (hc : 0 < c) (i : ℕ) : Eval Frac :=
  let d := 2*i+1
  let s := mul (mul (power minusOne i) (power (unitFrac c hc) d))
    (read (unitFrac d (by omega)))
  ⟨s.out,max d.size (max 2 s.bits),max 2 (1+s.slots),s.ops+3⟩

theorem term_val (c : ℕ) (hc : 0 < c) (i : ℕ) : (term c hc i).out.val =
    (-1 : ℚ)^i * (1/(c : ℚ))^(2*i+1) / ((2*i+1 : ℕ) : ℚ) := by
  simp only [term,mul_val,power_val,read_val]
  simp [unitFrac,minusOne,Frac.val,div_eq_mul_inv]

theorem term_bound (c : ℕ) (hc : 0 < c) (small : c.size ≤ 8) (i : ℕ) :
    FitsQ (term c hc i) (100*(i+1)) := by
  have hx : FitsQ (read (unitFrac c hc)) 8 :=
    read_fits _ _ (by simp [Frac.width,unitFrac,small]) (by decide)
  have hs : FitsQ (read minusOne) 2 := by unfold FitsQ Fits read minusOne Frac.width; decide
  have hd := size_self (2*i+1)
  have ho : FitsQ (read (unitFrac (2*i+1) (by omega))) (2*i+3) :=
    read_fits _ _ (by simp [Frac.width,unitFrac]; omega) (by omega)
  have hh := mul_fits (mul_fits (power_bound _ hs i) (power_bound _ hx (2*i+1))) ho
  obtain ⟨⟨wb,sl,op⟩,val⟩ := hh
  exact ⟨⟨by dsimp only [term]; omega,by dsimp only [term]; omega,
    by dsimp only [term]; omega⟩,by dsimp only [term]; omega⟩

def series (c : ℕ) (hc : 0 < c) : ℕ → Eval Frac
  | 0 => frame 0 (integer 0)
  | i+1 => frame (i+1) (add (series c hc i) (term c hc i))

@[simp] theorem series_val (c : ℕ) (hc : 0 < c) (i : ℕ) :
    (series c hc i).out.val = arctanPartialSum (1/c) i := by
  induction i with
  | zero => simp [series]
  | succ i ih => simp [series,ih,term_val,arctanPartialSum_succ]

theorem series_bound (c : ℕ) (hc : 0 < c) (small : c.size ≤ 8) (i : ℕ) :
    FitsQ (series c hc i) (110*(i+1)^2) := by
  induction i with
  | zero =>
    apply (frame_fitsQ (integer_fits 0) (by decide : Nat.size 0 ≤ _)).mono
    decide
  | succ i ih =>
    have h := add_fits ih (term_bound c hc small i)
    have hi : (i+1).size ≤ 110*(i+1)^2 + 100*(i+1) + 4 := by
      have := size_self (i+1); omega
    exact (frame_fitsQ h hi).mono (by nlinarith only [Nat.zero_le i])

def machin (upper : Bool) (j : ℕ) : Eval Frac :=
  let a := 2*(j+1)
  let n := a+upper.toNat
  let m := a+(!upper).toNat
  let s := add (mul (integer 16) (series 5 (by decide) n))
    (mul (integer (-4)) (series 239 (by decide) m))
  ⟨s.out,max n.size (max m.size s.bits),max 3 (2+s.slots),s.ops+4⟩

@[simp] theorem machin_val (b : Bool) (j : ℕ) :
    (machin b j).out.val = if b then hi j else lo j := by
  cases b <;> simp [machin,lo,hi] <;> ring

theorem machin_bound (b : Bool) (j : ℕ) : FitsQ (machin b j) (1000*(j+2)^2) := by
  let a := 2*(j+1)
  let n := a+b.toNat
  let m := a+(!b).toNat
  have h := add_fits (mul_fits (integer_fits 16) (series_bound 5 (by decide) (by decide) n))
    (mul_fits (integer_fits (-4)) (series_bound 239 (by decide) (by decide) m))
  obtain ⟨⟨wb,sl,op⟩,val⟩ := h
  have h₁ := size_self n
  have h₂ := size_self m
  have num : (16 : ℤ).natAbs.size = 5 := by decide
  have den : (-4 : ℤ).natAbs.size = 3 := by decide
  rw [num,den] at wb sl op val
  have room : (5+2 + 110*(n+1)^2+4 + (3+2 + 110*(m+1)^2+4)+4) + 4 ≤ 1000*(j+2)^2 := by
    cases b <;> simp [n,m,a,Bool.toNat] <;> nlinarith only [Nat.zero_le j, Nat.zero_le (j^2)]
  have small : n+ m + 3 ≤ 1000*(j+2)^2 := by
    cases b <;> simp [n,m,a,Bool.toNat] <;> nlinarith only [Nat.zero_le j, Nat.zero_le (j^2)]
  change FitsQ ⟨_,max n.size (max m.size _),max 3 (2+_),_+4⟩ _
  simp only [FitsQ,Fits]
  dsimp only [n,m,a] at *
  omega

end GDD.Alg.Exact.Numeric
