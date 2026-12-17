module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A register evaluation of unreduced fractions. Binary operations evaluate the left
operand first, retain its two words while evaluating the right operand, then overwrite
the operand registers. The observer records values before cancellation. -/

@[expose] public section
namespace GDD.Alg.Exact.Numeric

structure Frac where
  num : ℤ
  den : ℕ
  pos : 0 < den

def Frac.val (x : Frac) : ℚ := (x.num : ℚ) / x.den
def Frac.width (x : Frac) := max x.num.natAbs.size x.den.size

structure Eval (α : Type) where
  out : α
  bits : ℕ
  slots : ℕ
  ops : ℕ

def Fits (e : Eval α) (b : ℕ) : Prop := e.bits ≤ b ∧ e.slots ≤ b ∧ e.ops ≤ b
def FitsQ (e : Eval Frac) (b : ℕ) : Prop := Fits e b ∧ e.out.width ≤ b

theorem Fits.mono {e : Eval α} {a b} (h : Fits e a) (le : a ≤ b) : Fits e b :=
  ⟨h.1.trans le,h.2.1.trans le,h.2.2.trans le⟩

theorem FitsQ.mono {e a b} (h : FitsQ e a) (le : a ≤ b) : FitsQ e b :=
  ⟨h.1.mono le,h.2.trans le⟩

def read (x : Frac) : Eval Frac := ⟨x,x.width,2,2⟩
def rat (q : ℚ) := read ⟨q.num,q.den,q.den_pos⟩
def integer (z : ℤ) := read ⟨z,1,by decide⟩

@[simp] theorem read_val (x : Frac) : (read x).out.val = x.val := rfl
@[simp] theorem rat_val (q : ℚ) : (rat q).out.val = q := Rat.num_div_den q
@[simp] theorem integer_val (z : ℤ) : (integer z).out.val = z := by simp [integer, read, Frac.val]

theorem read_fits (x : Frac) (b : ℕ) (h : x.width ≤ b) (h₂ : 2 ≤ b) : FitsQ (read x) b :=
  ⟨⟨h,h₂,h₂⟩,h⟩

theorem rat_fits {q : ℚ} {w : ℕ} (h : q.num.natAbs.size ≤ w ∧ q.den.size ≤ w) :
    FitsQ (rat q) (w+2) := read_fits _ _ (by unfold Frac.width; dsimp; omega) (by omega)

theorem integer_fits (z : ℤ) : FitsQ (integer z) (z.natAbs.size+2) :=
  read_fits _ _ (by simp [Frac.width]) (by omega)

def join (x y : Eval Frac) (z : α) (w registers steps : ℕ) : Eval α :=
  ⟨z, max x.bits (max y.bits w), max x.slots (max (2+y.slots) registers), x.ops+y.ops+steps⟩

def add (x y : Eval Frac) : Eval Frac :=
  let l := x.out.num * y.out.den
  let r := y.out.num * x.out.den
  let z : Frac := ⟨l+r,x.out.den*y.out.den,Nat.mul_pos x.out.pos y.out.pos⟩
  join x y z (max l.natAbs.size (max r.natAbs.size z.width)) 4 4

def mul (x y : Eval Frac) : Eval Frac :=
  let z : Frac := ⟨x.out.num*y.out.num,x.out.den*y.out.den,Nat.mul_pos x.out.pos y.out.pos⟩
  join x y z z.width 4 2

def neg (x : Eval Frac) : Eval Frac :=
  ⟨⟨-x.out.num,x.out.den,x.out.pos⟩,max x.bits x.out.num.natAbs.size,x.slots,x.ops+1⟩

/-- Both cross products are live before the test. Its flag overwrites the first word. -/
def test (strict : Bool) (x y : Eval Frac) : Eval Bool :=
  let l := x.out.num*y.out.den
  let r := y.out.num*x.out.den
  let yes := if strict then decide (l < r) else decide (l ≤ r)
  join x y yes (max l.natAbs.size (max r.natAbs.size yes.toNat.size)) 4 3

@[simp] theorem add_val (x y) : (add x y).out.val = x.out.val + y.out.val := by
  have hx : (x.out.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.out.pos.ne'
  have hy : (y.out.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.out.pos.ne'
  simp [add,join,Frac.val]
  field_simp

@[simp] theorem mul_val (x y) : (mul x y).out.val = x.out.val * y.out.val := by
  simp [mul,join,Frac.val,div_mul_div_comm]

@[simp] theorem neg_val (x) : (neg x).out.val = -x.out.val := by
  simp [neg,Frac.val,neg_div]

theorem test_spec (s : Bool) (x y) : (test s x y).out = true ↔
    if s then x.out.val < y.out.val else x.out.val ≤ y.out.val := by
  have hx : (0 : ℚ) < x.out.den := Nat.cast_pos.mpr x.out.pos
  have hy : (0 : ℚ) < y.out.den := Nat.cast_pos.mpr y.out.pos
  cases s <;> simp [test,join,Frac.val,div_lt_div_iff₀ hx hy,div_le_div_iff₀ hx hy]
  all_goals exact_mod_cast Iff.rfl

theorem mul_size (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl).le
    (by positivity)

theorem add_size (a b : ℤ) : (a+b).natAbs.size ≤ max a.natAbs.size b.natAbs.size+1 := by
  apply Nat.size_le.mpr
  have ha := Nat.size_le.mp (le_max_left a.natAbs.size b.natAbs.size)
  have hb := Nat.size_le.mp (le_max_right a.natAbs.size b.natAbs.size)
  exact (Int.natAbs_add_le ..).trans_lt (by rw [pow_succ]; omega)

private theorem prod_size {a b} (x y : Eval Frac) (hx : FitsQ x a) (hy : FitsQ y b) :
    (x.out.num * (y.out.den : ℤ)).natAbs.size ≤ a+b ∧
    (y.out.num * (x.out.den : ℤ)).natAbs.size ≤ a+b ∧
    (x.out.num*y.out.num).natAbs.size ≤ a+b ∧ (x.out.den*y.out.den).size ≤ a+b := by
  obtain ⟨x₁,x₂⟩ := max_le_iff.mp hx.2
  obtain ⟨y₁,y₂⟩ := max_le_iff.mp hy.2
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact ⟨(mul_size ..).trans (by omega),(mul_size ..).trans (by omega),
    (mul_size ..).trans (by omega),(mul_size ..).trans (by omega)⟩

theorem add_fits {x y a b} (hx : FitsQ x a) (hy : FitsQ y b) : FitsQ (add x y) (a+b+4) := by
  obtain ⟨l,r,_,d⟩ := prod_size x y hx hy
  have sum := add_size (x.out.num * y.out.den) (y.out.num * x.out.den)
  rcases hx.1 with ⟨_,_,_⟩; rcases hy.1 with ⟨_,_,_⟩
  simp only [FitsQ,Fits,add,join,Frac.width]
  omega

theorem mul_fits {x y a b} (hx : FitsQ x a) (hy : FitsQ y b) : FitsQ (mul x y) (a+b+4) := by
  obtain ⟨_,_,l,d⟩ := prod_size x y hx hy
  rcases hx.1 with ⟨_,_,_⟩; rcases hy.1 with ⟨_,_,_⟩
  simp only [FitsQ,Fits,mul,join,Frac.width]
  omega

theorem neg_fits {x a} (hx : FitsQ x a) : FitsQ (neg x) (a+1) := by
  obtain ⟨⟨_,_,_⟩,h⟩ := hx
  simp only [FitsQ,Fits,neg,Frac.width,Int.natAbs_neg] at *
  omega

theorem test_fits (s) {x y a b} (hx : FitsQ x a) (hy : FitsQ y b) : Fits (test s x y) (a+b+4) := by
  obtain ⟨l,r,_,_⟩ := prod_size x y hx hy
  rcases hx.1 with ⟨_,_,_⟩; rcases hy.1 with ⟨_,_,_⟩
  have bit (f : Bool) : f.toNat.size ≤ 1 := by cases f <;> decide
  simp only [Fits,test,join]
  have := bit (if s then decide (x.out.num*y.out.den < y.out.num*x.out.den)
    else decide (x.out.num*y.out.den ≤ y.out.num*x.out.den))
  omega

/-- Release a predicate word at the branch, before entering the selected successor. -/
def branch (p : Eval Bool) (t f : Unit → Eval α) : Eval α :=
  let next := if p.out then t () else f ()
  ⟨next.out,max p.bits next.bits,max p.slots next.slots,p.ops+1+next.ops⟩

theorem branch_fits {p : Eval Bool} {t f : Unit → Eval α} {a b}
    (hp : Fits p a) (ht : p.out = true → Fits (t ()) b) (hf : p.out = false → Fits (f ()) b) :
    Fits (branch p t f) (a+b+1) := by
  obtain ⟨_,_,_⟩ := hp
  cases e : p.out
  · obtain ⟨_,_,_⟩ := hf e; simp [Fits,branch,e]; omega
  · obtain ⟨_,_,_⟩ := ht e; simp [Fits,branch,e]; omega

def flag (b : Bool) : Eval Bool := ⟨b,b.toNat.size,1,1⟩

theorem flag_fits (b : Bool) : Fits (flag b) 1 := by cases b <;> unfold Fits flag <;> decide

/-- An integer loop counter is kept over the recursive body. It is decremented
on entry and the zero test is charged even at the last entry. -/
def frame (counter : ℕ) (body : Eval α) : Eval α :=
  ⟨body.out,max counter.size (max 1 body.bits),1+body.slots,
    (if counter = 0 then 1 else 2) + body.ops⟩

@[simp] theorem frame_out (k : ℕ) (e : Eval α) : (frame k e).out = e.out := rfl

theorem frame_fits {e : Eval α} {b k} (h : Fits e b) (hk : k.size ≤ b) :
    Fits (frame k e) (b+2) := by
  obtain ⟨_,_,_⟩ := h
  simp only [Fits,frame]
  split <;> omega

theorem frame_fitsQ {e b k} (h : FitsQ e b) (hk : k.size ≤ b) :
    FitsQ (frame k e) (b+2) := ⟨frame_fits h.1 hk,h.2.trans (by omega)⟩

/-- Keep both fraction words until the continuation has returned. An input
can be read more than once inside that continuation, with two loads each time. -/
def keep (x : Eval Frac) (f : Frac → Eval α) : Eval α :=
  let y := f x.out
  ⟨y.out,max x.bits y.bits,max x.slots (2+y.slots),x.ops+y.ops⟩

theorem keep_fits {x : Eval Frac} {f : Frac → Eval α} {a b}
    (hx : FitsQ x a) (hf : Fits (f x.out) b) : Fits (keep x f) (a+b+2) := by
  rcases hx.1 with ⟨_,_,_⟩; rcases hf with ⟨_,_,_⟩
  simp only [Fits,keep]; omega

theorem size_self (i : ℕ) : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self

end GDD.Alg.Exact.Numeric
