import G2.ScalarRounded
import GDD.Alg.Exact.NumericGridMeter

/-!
Integer arithmetic for the coin. The executable versions below use the supplied
`Eval` and `Frac`. Each refinement equality includes bits, slots and operations.
This lets the executable avoid the proof dependencies of `Nat.size` and of
canonical rational constructors. Width observers do not drive any arithmetic.
-/

namespace CVPRelease.Coin.Trace
open GDD.Alg.Exact.Numeric

/-- Observer only. The actual length calculation used for precision is a loop. -/
def bits (n : ℕ) : ℕ := if n = 0 then 0 else n.log2 + 1

theorem bits_eq (n : ℕ) : bits n = n.size := by
  unfold bits
  split
  · next h => simp [h]
  · next h =>
    rw [Nat.log2_eq_log_two, ← size_pred_log]
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    omega

def width (x : Frac) := max (bits x.num.natAbs) (bits x.den)

theorem width_eq (x : Frac) : width x = x.width := by simp only [width, bits_eq, Frac.width]

def load (x : Frac) : Eval Frac := ⟨x, width x, 2, 2⟩
def input (x : ℚ) := load ⟨x.num, x.den, x.den_pos⟩
def literal (z : ℤ) := load ⟨z, 1, by decide⟩

theorem load_eq (x : Frac) : load x = read x := by rw [load, width_eq]; rfl
theorem input_eq (x : ℚ) : input x = rat x := load_eq _
theorem literal_eq (z : ℤ) : literal z = integer z := load_eq _

def times (x y : Eval Frac) : Eval Frac :=
  let z : Frac := ⟨x.out.num * y.out.num, x.out.den * y.out.den, Nat.mul_pos x.out.pos y.out.pos⟩
  join x y z (width z) 4 2

def plus (x y : Eval Frac) : Eval Frac :=
  let l := x.out.num * y.out.den
  let r := y.out.num * x.out.den
  let z : Frac := ⟨l+r, x.out.den * y.out.den, Nat.mul_pos x.out.pos y.out.pos⟩
  join x y z (max (bits l.natAbs) (max (bits r.natAbs) (width z))) 4 4

def opposite (x : Eval Frac) : Eval Frac :=
  ⟨⟨-x.out.num, x.out.den, x.out.pos⟩, max x.bits (bits x.out.num.natAbs), x.slots, x.ops+1⟩

def leTest (x y : Eval Frac) : Eval Bool :=
  let l := x.out.num * y.out.den
  let r := y.out.num * x.out.den
  let yes := decide (l ≤ r)
  join x y yes (max (bits l.natAbs) (max (bits r.natAbs) (bits yes.toNat))) 4 3

theorem times_eq (x y) : times x y = mul x y := by simp only [times, width_eq, mul]
theorem plus_eq (x y) : plus x y = add x y := by simp only [plus, bits_eq, width_eq, add]
theorem opposite_eq (x) : opposite x = neg x := by simp only [opposite, bits_eq, neg]
theorem leTest_eq (x y) : leTest x y = test false x y := by
  simp only [leTest, bits_eq, test, Bool.false_eq_true, ite_false]

private theorem abs_pos (z : ℤ) (hz : z ≠ 0) : 0 < z.natAbs :=
  match z with
  | .ofNat 0 => False.elim (hz rfl)
  | .ofNat (n+1) => Nat.zero_lt_succ n
  | .negSucc n => Nat.zero_lt_succ n

def invert (x : Eval Frac) : Eval Frac :=
  let n := x.out.num
  let d := x.out.den
  if hz : n = 0 then
    ⟨⟨0,1,by decide⟩, max x.bits 1, max x.slots 2, x.ops+3⟩
  else
    let z : Frac := ⟨if n < 0 then -(d : ℤ) else d, n.natAbs, abs_pos n hz⟩
    ⟨z, max x.bits (max 1 (width z)), max x.slots 2, x.ops+(if n < 0 then 5 else 3)⟩

theorem invert_eq (x) : invert x = reciprocal x := by
  simp only [invert, width_eq, reciprocal]

def loopFrame {α : Type} (counter : ℕ) (body : Eval α) : Eval α :=
  ⟨body.out, max (bits counter) (max 1 body.bits), 1+body.slots,
    (if counter = 0 then 1 else 2) + body.ops⟩

theorem loopFrame_eq {α : Type} (k : ℕ) (e : Eval α) : loopFrame k e = frame k e := by
  rw [loopFrame, bits_eq]; rfl

def powFrac (x : Frac) : ℕ → Eval Frac
  | 0 => loopFrame 0 (literal 1)
  | i+1 => loopFrame (i+1) (times (powFrac x i) (load x))

theorem powFrac_eq (x i) : powFrac x i = power x i := by
  induction i with
  | zero => rw [powFrac, loopFrame_eq, literal_eq, power]
  | succ i ih => rw [powFrac, loopFrame_eq, times_eq, ih, load_eq, power]

def atanTerm (c : ℕ) (hc : 0 < c) (i : ℕ) : Eval Frac :=
  let d := 2*i+1
  let s := times (times (powFrac minusOne i) (powFrac (unitFrac c hc) d))
    (load (unitFrac d (Nat.zero_lt_succ _)))
  ⟨s.out, max (bits d) (max 2 s.bits), max 2 (1+s.slots), s.ops+3⟩

theorem atanTerm_eq (c hc i) : atanTerm c hc i = term c hc i := by
  simp only [atanTerm, times_eq, powFrac_eq, load_eq, bits_eq, term]

def atanSum (c : ℕ) (hc : 0 < c) : ℕ → Eval Frac
  | 0 => loopFrame 0 (literal 0)
  | i+1 => loopFrame (i+1) (plus (atanSum c hc i) (atanTerm c hc i))

theorem atanSum_eq (c hc i) : atanSum c hc i = series c hc i := by
  induction i with
  | zero => rw [atanSum, loopFrame_eq, literal_eq, series]
  | succ i ih => rw [atanSum, loopFrame_eq, plus_eq, ih, atanTerm_eq, series]

/-- Lower endpoint. The series at 5 has even length and the one at 239 odd length. -/
def lower (j : ℕ) : Eval Frac :=
  let n := 2*(j+1)
  let m := n+1
  let s := plus (times (literal 16) (atanSum 5 (by decide) n))
    (times (literal (-4)) (atanSum 239 (by decide) m))
  ⟨s.out, max (bits n) (max (bits m) s.bits), max 3 (2+s.slots), s.ops+4⟩

theorem lower_eq (j) : lower j = machin false j := by
  simp only [lower, plus_eq, times_eq, literal_eq, atanSum_eq, bits_eq, machin]
  rfl

/-- Prove termination directly from division by two. This avoids the
propositional extensionality dependency of the general division bound. -/
private theorem halve_go (fuel m : ℕ) (hf : m < fuel) :
    Nat.div.go 2 Nat.zero_lt_two fuel m hf ≤ m ∧
    (0 < m → Nat.div.go 2 Nat.zero_lt_two fuel m hf < m) := by
  induction fuel generalizing m with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ fuel ih =>
    match m with
    | 0 => exact ⟨Nat.le_refl 0, fun h => False.elim (Nat.not_lt_zero _ h)⟩
    | 1 => exact ⟨Nat.zero_le 1, fun _ => Nat.zero_lt_succ 0⟩
    | m+2 =>
      have h : m < fuel := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ hf)
      have le := (ih m h).1
      exact ⟨Nat.le_succ_of_le (Nat.succ_le_succ le), fun _ =>
        Nat.succ_le_succ (Nat.succ_le_succ le)⟩

private theorem half_lt (m : ℕ) (h : m ≠ 0) : m/2 < m := by
  change Nat.div m 2 < m
  rw [Nat.div.eq_def]
  exact (halve_go _ m (Nat.lt_succ_self m)).2 (Nat.pos_of_ne_zero h)

/-- One zero test, division and increment per nonzero word. -/
def bitLength (m : ℕ) : Eval ℕ :=
  if _hm : m = 0 then ⟨0,1,1,2⟩ else
    let u := bitLength (m/2)
    ⟨u.out+1, max (bits m) (max u.bits (bits (u.out+1))), max 1 u.slots, u.ops+3⟩
termination_by m
decreasing_by exact half_lt _ _hm

theorem bitLength_eq (m : ℕ) : bitLength m = lengthRun m := by
  rw [bitLength, lengthRun]
  split
  · rfl
  · simp only [bitLength_eq (m/2), bits_eq]
termination_by m
decreasing_by omega

/-- Two Euclidean remainder steps per recursive call. -/
def gcdRun (a b : ℕ) : Eval ℕ :=
  let w := max 1 (max (bits a) (bits b))
  if _ha : a = 0 then ⟨b,w,2,1⟩ else
    let r := b%a
    if _hr : r = 0 then ⟨a,max w (bits r),2,3⟩ else
      let s := a%r
      let u := gcdRun s r
      ⟨u.out,max w (max (bits r) (max (bits s) u.bits)),max 2 u.slots,5+u.ops⟩
termination_by a
decreasing_by
  exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero _hr)) (Nat.mod_lt _ (Nat.pos_of_ne_zero _ha))

theorem gcdRun_eq (a b : ℕ) : gcdRun a b = euclid a b := by
  rw [gcdRun, euclid]
  simp only [bits_eq]
  split
  · rfl
  · split
    · rfl
    · rw [gcdRun_eq (a%(b%a)) (b%a)]
termination_by a
decreasing_by
  exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption)))
    (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption)))

/-- The two reduced words suffice for logarithms. No rational constructor is needed. -/
def reducePair (x : Eval Frac) : Eval (ℤ × ℕ) :=
  let n := x.out.num
  let d := x.out.den
  let g := gcdRun n.natAbs d
  let a := n/g.out
  let b := d/g.out
  ⟨(a,b), max x.bits (max g.bits (max (bits a.natAbs) (bits b))),
    max x.slots (2+g.slots), x.ops+1+g.ops+2⟩

def words (q : Eval ℚ) : Eval (ℤ × ℕ) :=
  ⟨(q.out.num, q.out.den), q.bits, q.slots, q.ops⟩

theorem reducePair_eq (x) : reducePair x = words (canonical x) := by
  simp only [reducePair, gcdRun_eq, bits_eq, words, canonical]

end CVPRelease.Coin.Trace
