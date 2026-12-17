import ExactCVP.ReleaseCoinArithmetic

/-!
Logarithm, grid tests and integer bisection. The reduced midpoint travels as two
words. Equality to the supplied meter is for the entire evaluation, including
both endpoints at every prefix, without imposing monotonicity on the log tests.
-/

namespace CVPRelease.Coin.Trace
open GDD.Alg.Exact.Numeric

def oddTerm (z : Frac) (i : ℕ) : Eval Frac :=
  let d := 2*i+1
  let v := times (powFrac z d) (load (unitFrac d (Nat.zero_lt_succ _)))
  ⟨v.out, max (bits d) (max 2 v.bits), max 2 (1+v.slots), v.ops+3⟩

theorem oddTerm_eq (z i) : oddTerm z i = logTerm z i := by
  simp only [oddTerm, times_eq, powFrac_eq, load_eq, bits_eq, logTerm]

def oddSum (z : Frac) : ℕ → Eval Frac
  | 0 => loopFrame 0 (literal 0)
  | i+1 => loopFrame (i+1) (plus (oddSum z i) (oddTerm z i))

theorem oddSum_eq (z t) : oddSum z t = logSum z t := by
  induction t with
  | zero => rw [oddSum, loopFrame_eq, literal_eq, logSum]
  | succ i ih => rw [oddSum, loopFrame_eq, plus_eq, ih, oddTerm_eq, logSum]

def smallLog (y : Eval Frac) (t : ℕ) : Eval Frac :=
  let z := times (plus y (literal (-1))) (invert (plus y (literal 1)))
  keep z fun u => times (literal 2) (oddSum u t)

theorem smallLog_eq (y t) : smallLog y t = logEval y t := by
  simp only [smallLog, times_eq, plus_eq, literal_eq, invert_eq, oddSum_eq, logEval, ratio]

def natLog (m t : ℕ) : Eval Frac :=
  let l := bitLength m
  let k := l.out-1
  let d := bitLength k
  let p := t+1+d.out
  let two : Frac := ⟨2,1,by decide⟩
  let y := times (literal m) (invert (powFrac two k))
  let run := plus (times (literal k) (smallLog (literal 2) p)) (smallLog y (t+1))
  ⟨run.out, max l.bits (max d.bits (max (bits p) run.bits)),
    max l.slots (max (1+d.slots) (3+run.slots)), l.ops+1+d.ops+3+run.ops⟩

theorem natLog_eq (m t) : natLog m t = logNatRun m t := by
  simp only [natLog, bitLength_eq, times_eq, literal_eq, invert_eq, powFrac_eq, plus_eq,
    smallLog_eq, bits_eq, logNatRun]

def pairLog (q : ℤ × ℕ) (t : ℕ) : Eval Frac :=
  let u := plus (natLog q.1.natAbs (t+1)) (opposite (natLog q.2 (t+1)))
  ⟨u.out, max (bits (t+1)) (max (max (bits q.1.natAbs) (bits q.2)) u.bits),
    max 3 (1+u.slots), u.ops+4⟩

theorem pairLog_eq (q : ℚ) (t : ℕ) : pairLog (q.num, q.den) t = logRatRun q t := by
  simp only [pairLog, plus_eq, natLog_eq, opposite_eq, bits_eq, logRatRun]

def signedLE (a b : ℤ) : Eval Bool :=
  let yes := decide (a ≤ b)
  ⟨yes, max (bits a.natAbs) (max (bits b.natAbs) (bits yes.toNat)), 2, 3⟩

def answer (b : Bool) : Eval Bool := ⟨b, bits b.toNat, 1, 1⟩

def compareLog (q : Eval (ℤ × ℕ)) (score : Frac) (t : ℕ) : Eval Bool :=
  let e := leTest (pairLog q.out t) (load score)
  ⟨e.out, max q.bits e.bits, max q.slots (2+e.slots), q.ops+e.ops⟩

theorem compareLog_eq (q : Eval ℚ) (score t) :
    compareLog (words q) score t =
      useRat q (fun r => test false (logRatRun r t) (read score)) := by
  simp only [compareLog, words, leTest_eq, pairLog_eq, load_eq, useRat]

def trial (s : Frac) (a D : ℕ) (pos : 0 < D) (i : ℤ) : Eval Bool :=
  branch (signedLE i 0) (fun _ => answer true) (fun _ =>
    branch (signedLE D i) (fun _ => answer false) (fun _ =>
      compareLog (reducePair (load ⟨i,D,pos⟩)) s (a+2)))

theorem trial_eq (s a D pos i) : trial s a D pos i = gridTrial s a D pos i := by
  simp only [trial, signedLE, answer, bits_eq, reducePair_eq, load_eq, compareLog_eq,
    gridTrial, intLE, flag]

def doubleLoop : ℕ → Eval ℕ
  | 0 => loopFrame 0 ⟨1,1,1,1⟩
  | n+1 =>
    let p := doubleLoop n
    let y := 2*p.out
    loopFrame (n+1) ⟨y, max p.bits (max 2 (bits y)), max 2 p.slots, p.ops+1⟩

theorem doubleLoop_eq (n) : doubleLoop n = twoPower n := by
  induction n with
  | zero => rw [doubleLoop, loopFrame_eq, twoPower]
  | succ n ih => simp only [doubleLoop, loopFrame_eq, ih, bits_eq, twoPower]

/-- Direct positivity keeps the endpoint constructor independent of the cost proof. -/
theorem doubleLoop_pos : ∀ n, 0 < (doubleLoop n).out
  | 0 => Nat.zero_lt_succ 0
  | n+1 => Nat.mul_pos Nat.zero_lt_two (doubleLoop_pos n)

theorem doubleLoop_spec (n) :
    (doubleLoop n).out = 2^n ∧ Fits (doubleLoop n) (3*n+3) := by
  rw [doubleLoop_eq]
  exact twoPower_spec n

def walk (s : Frac) (a D : ℕ) (pos : 0 < D) : ℕ → Eval (ℤ × ℤ)
  | 0 => loopFrame 0 ⟨(0,D),bits D,2,2⟩
  | k+1 =>
    let prev := walk s a D pos k
    let sum := prev.out.1+prev.out.2
    let mid := sum/2
    let cmp := trial s a D pos mid
    let next := if cmp.out then (mid,prev.out.2) else (prev.out.1,mid)
    loopFrame (k+1) ⟨next,
      max prev.bits (max 2 (max (bits sum.natAbs) (max (bits mid.natAbs) cmp.bits))),
      max prev.slots (3+cmp.slots), prev.ops+2+cmp.ops+2⟩

theorem walk_eq (s a D pos k) : walk s a D pos k = gridWalk s a D pos k := by
  induction k with
  | zero => simp only [walk, loopFrame_eq, bits_eq, gridWalk]
  | succ k ih => simp only [walk, loopFrame_eq, ih, trial_eq, bits_eq, gridWalk]

end CVPRelease.Coin.Trace
