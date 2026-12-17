import ExactCVP.ReleaseCoinGrid

/-!
Precision and signed log weight for a grid at level `h+1`. The sign change
acts on the numerator of the input fraction. No rational multiplication or
reduction of the score is performed by the executable.
-/

namespace CVPRelease.Coin
open GDD.Alg.Exact.Numeric

/-- A common upper bound on the magnitudes of the two input words, in bits. -/
def HasWidth (x : ℚ) (w : ℕ) : Prop := x.num.natAbs.size ≤ w ∧ x.den.size ≤ w

def inputWidth (x : ℚ) : ℕ := max (Trace.bits x.num.natAbs) (Trace.bits x.den)

theorem hasWidth_iff (x w) : HasWidth x w ↔ inputWidth x ≤ w := by
  simp only [HasWidth, inputWidth, Trace.bits_eq, max_le_iff]

theorem hasWidth (x) : HasWidth x (inputWidth x) := (hasWidth_iff ..).mpr le_rfl

/-- Load the numerator, take its magnitude, count bits by halving, load h,
and add 1, 2 and the length. The final sum dominates the smaller counters. -/
def precision (h : ℕ) (x : ℚ) : Eval ℕ :=
  let l := Trace.bitLength x.num.natAbs
  let j := h+1+2+l.out
  ⟨j, max (Trace.bits x.num.natAbs) (max (Trace.bits j) (max 2 l.bits)),
    max 3 l.slots, l.ops+6⟩

theorem precision_val (h x) : (precision h x).out = h+1+2+x.num.natAbs.size := by
  simp only [precision, Trace.bitLength_eq, (lengthRun_spec _).1]

theorem precision_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    (precision h x).out ≤ w+h+3 ∧ Fits (precision h x) (3*(w+h)+8) := by
  obtain ⟨eq, wb, sl, op⟩ := lengthRun_spec x.num.natAbs
  have := hw.1
  have := size_self (h+1+2+x.num.natAbs.size)
  simp only [precision, Trace.bitLength_eq, Trace.bits_eq, eq, Fits]
  omega

/-- Keep one word while its consumer runs and charge a copy into the consumer. -/
def withWord {α : Type} (u : Eval ℕ) (f : ℕ → Eval α) : Eval α :=
  let e := f u.out
  ⟨e.out, max u.bits e.bits, max u.slots (1+e.slots), u.ops+1+e.ops⟩

theorem withWord_bound {α : Type} {u : Eval ℕ} {f : ℕ → Eval α} {a b}
    (hu : Fits u a) (hf : Fits (f u.out) b) : Fits (withWord u f) (a+b+1) := by
  rcases hu with ⟨_,_,_⟩
  rcases hf with ⟨_,_,_⟩
  simp only [withWord, Fits]
  omega

/-- Evaluate the two signed factors with the lower Machin endpoint on the right. -/
def productAt (x : ℚ) (j : ℕ) : Eval Frac :=
  Trace.times (Trace.opposite (Trace.input x)) (Trace.lower j)

theorem productAt_eq (x j) :
    productAt x j = mul (neg (rat x)) (machin false j) := by
  rw [productAt, Trace.times_eq, Trace.opposite_eq, Trace.input_eq, Trace.lower_eq]

def score (h : ℕ) (x : ℚ) : Eval Frac := withWord (precision h x) (productAt x)

theorem score_val (h x) :
    (score h x).out.val = scaleA (-x) piA (h+1+2) := by
  simp only [score, withWord, precision_val, productAt_eq, mul_val, neg_val, rat_val,
    machin_val, Bool.false_eq_true, ite_false, scaleA, Rat.neg_num, Int.natAbs_neg, piA]

/-- The integer argument of the lower endpoint and the complete endpoint cost. -/
theorem lower_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    FitsQ (Trace.lower (precision h x).out) (1000*((w+h+5)*(w+h+5))) := by
  rw [Trace.lower_eq, ← sq]
  apply (machin_bound ..).mono
  have := (precision_bound hw h).1
  gcongr 1000 * ?_ ^ 2
  omega

theorem productAt_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    FitsQ (productAt x (precision h x).out) (w+3+1000*((w+h+5)*(w+h+5))+4) := by
  have m := lower_bound hw h
  rw [Trace.lower_eq] at m
  rw [productAt_eq]
  exact mul_fits (neg_fits (rat_fits hw)) m

def scorePrice (n : ℕ) := 1000*((n+5)*(n+5)) + 4*n + 16

theorem score_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    FitsQ (score h x) (scorePrice (w+h)) := by
  have prod := productAt_bound hw h
  have run := withWord_bound (f := productAt x) (precision_bound hw h).2 prod.1
  exact ⟨run.mono (by unfold scorePrice; omega), prod.2.trans (by unfold scorePrice; omega)⟩

theorem score_room (n : ℕ) : n+4 ≤ scorePrice n := by unfold scorePrice; omega

end CVPRelease.Coin
