import ExactCVP.ReleaseCoinWalk

/-!
The integer coin and its optional cutoff. The numerator interface stops after
rounding. The fraction interface also builds the public denominator, including
on the early exit. Neither interface evaluates a real function.
-/

namespace CVPRelease.Coin
open GDD.Alg.Exact.Numeric G2.CVPBridge

/-- Load the left endpoint, test its sign, branch and write zero or its
magnitude. Load 2, add, load 4 and divide. The division is Euclidean. -/
def roundIndex (i : ℤ) : Eval ℕ :=
  let v := i.toNat
  let u := v+2
  let m := u/4
  ⟨m, max 3 (max (Trace.bits i.natAbs)
    (max (Trace.bits v) (max (Trace.bits u) (Trace.bits m)))), 3, 8⟩

theorem roundIndex_spec {h : ℕ} {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ 2^(h+2)) :
    i.toNat.size ≤ h+3 ∧ (i.toNat+2).size ≤ h+4 ∧
    (roundIndex i).out ≤ 2^h ∧ (roundIndex i).out.size ≤ h+1 ∧
    Fits (roundIndex i) (h+8) := by
  have v : i.toNat ≤ 2^(h+2) := Int.toNat_le.mpr (by exact_mod_cast hi)
  have mag : i.natAbs = i.toNat := by omega
  have vs := Nat.size_le_size v
  rw [Nat.size_pow] at vs
  have u : (i.toNat+2).size ≤ h+4 := by
    apply Nat.size_le.mpr
    rw [show h+4 = h+2+2 by omega, pow_add]
    have := Nat.two_pow_pos (h+2)
    omega
  have m : (i.toNat+2)/4 ≤ 2^h := by
    rw [pow_add] at v
    omega
  have ms := Nat.size_le_size m
  rw [Nat.size_pow] at ms
  refine ⟨vs, u, m, ms, ?_⟩
  simp only [roundIndex, Fits, Trace.bits_eq, mag]
  omega

/-- Exact arithmetic implementation of the uncut G2 numerator. -/
def roundedRun (h : ℕ) (x : ℚ) : Eval ℕ :=
  let e := fine h x
  let r := roundIndex e.out.1
  ⟨r.out, max e.bits r.bits, max e.slots (2+r.slots), e.ops+r.ops⟩

theorem roundedRun_eq (h x) : (roundedRun h x).out = roundedCoin h x := by
  change ((fine h x).out.1.toNat+2)/4 = _
  rw [fine_index]
  rfl

theorem roundedRun_range (h x) :
    (roundedRun h x).out ≤ 2^h ∧ (roundedRun h x).out.size ≤ h+1 := by
  obtain ⟨lo, hi⟩ := fine_range h x
  obtain ⟨_, _, le, size, _⟩ := roundIndex_spec lo hi
  exact ⟨le, size⟩

def roundPrice (n : ℕ) := scorePrice n + walkPrice n + 4*n + 28

theorem roundedRun_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    Fits (roundedRun h x) (roundPrice (w+h)) := by
  obtain ⟨lo, hi⟩ := fine_range h x
  obtain ⟨_, _, _, _, wb, sl, op⟩ := roundIndex_spec lo hi
  obtain ⟨_, _, _⟩ := fine_bound hw h
  simp only [roundedRun, Fits, roundPrice]
  omega

/-- Compare h with x by signed cross products, including both operand loads. -/
def cutoffTest (h : ℕ) (x : ℚ) : Eval Bool :=
  Trace.leTest (Trace.literal h) (Trace.input x)

theorem cutoffTest_eq (h x) : (cutoffTest h x).out = true ↔ (h : ℚ) ≤ x := by
  rw [cutoffTest, Trace.leTest_eq, Trace.literal_eq, Trace.input_eq, test_spec]
  simp

theorem cutoffTest_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    Fits (cutoffTest h x) (w+h+8) := by
  rw [cutoffTest, Trace.leTest_eq, Trace.literal_eq, Trace.input_eq]
  apply (test_fits false (integer_fits h) (rat_fits hw)).mono
  rw [Int.natAbs_natCast]
  have := size_self h
  omega

/-- The true branch loads a single zero. The false branch alone runs the grid. -/
def cutoffRun (h : ℕ) (x : ℚ) : Eval ℕ :=
  branch (cutoffTest h x) (fun _ => ⟨0,1,1,1⟩) (fun _ => roundedRun h x)

theorem cutoffRun_of_ge {h : ℕ} {x : ℚ} (hx : (h : ℚ) ≤ x) :
    (cutoffRun h x).out = 0 ∧ (cutoffRun h x).ops = 9 := by
  simp only [cutoffRun, branch, (cutoffTest_eq h x).mpr hx, ite_true]
  exact ⟨True.intro, rfl⟩

theorem cutoffRun_of_lt {h : ℕ} {x : ℚ} (hx : x < h) :
    (cutoffRun h x).out = roundedCoin h x ∧
    (cutoffRun h x).ops = 8+(roundedRun h x).ops := by
  have no : (cutoffTest h x).out ≠ true := mt (cutoffTest_eq h x).mp (not_le.mpr hx)
  simp only [cutoffRun, branch, no]
  exact ⟨roundedRun_eq h x, rfl⟩

theorem cutoffRun_eq (h x) :
    (cutoffRun h x).out = if (h : ℚ) ≤ x then 0 else roundedCoin h x := by
  split
  · next hx => exact (cutoffRun_of_ge hx).1
  · next hx => exact (cutoffRun_of_lt (lt_of_not_ge hx)).1

theorem cutoffRun_range (h x) :
    (cutoffRun h x).out ≤ 2^h ∧ (cutoffRun h x).out.size ≤ h+1 := by
  rw [cutoffRun_eq, ← roundedRun_eq]
  split
  · simp
  · exact roundedRun_range h x

def cutoffPrice (n : ℕ) := roundPrice n + n + 9

theorem cutoffRun_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    Fits (cutoffRun h x) (cutoffPrice (w+h)) := by
  have z : Fits (α := ℕ) ⟨0,1,1,1⟩ (roundPrice (w+h)) := by
    simp only [Fits, roundPrice]
    omega
  exact (branch_fits (cutoffTest_bound hw h) (t := fun _ => ⟨0,1,1,1⟩)
    (f := fun _ => roundedRun h x) (fun _ => z)
    (fun _ => roundedRun_bound hw h)).mono (by unfold cutoffPrice; omega)

/-- Retain the numerator over a load of h and a fresh doubling loop.
Two moves write the unreduced pair, so its denominator is exactly 2^h. -/
def attachDen (h : ℕ) (m : Eval ℕ) : Eval Frac :=
  let d := Trace.doubleLoop h
  let q : Frac := ⟨m.out, d.out, Trace.doubleLoop_pos h⟩
  ⟨q, max m.bits (max (Trace.bits h) (max d.bits (Trace.width q))),
    max m.slots (max 2 (1+d.slots)), m.ops+1+d.ops+2⟩

theorem attachDen_words (h m) :
    (attachDen h m).out.num = (m.out : ℤ) ∧ (attachDen h m).out.den = 2^h ∧
    (attachDen h m).out.den.size = h+1 := by
  have eq := (Trace.doubleLoop_spec h).1
  exact ⟨rfl, eq, by change (Trace.doubleLoop h).out.size = _; rw [eq, Nat.size_pow]⟩

theorem attachDen_bound {m : Eval ℕ} {b h : ℕ} (hm : Fits m b) (hs : m.out.size ≤ h+1) :
    (attachDen h m).out.width ≤ h+1 ∧ FitsQ (attachDen h m) (b+3*h+6) := by
  have width : (attachDen h m).out.width ≤ h+1 := by
    obtain ⟨num, _, den⟩ := attachDen_words h m
    unfold Frac.width
    rw [num, Int.natAbs_natCast]
    exact max_le hs den.le
  refine ⟨width, ?_, width.trans (by omega)⟩
  obtain ⟨_,_,_⟩ := hm
  obtain ⟨_,_,_⟩ := (Trace.doubleLoop_spec h).2
  have := size_self h
  simp only [Fits, attachDen, Trace.bits_eq, Trace.width_eq] at width ⊢
  omega

def roundedDyadic (h : ℕ) (x : ℚ) := attachDen h (roundedRun h x)
def cutoffDyadic (h : ℕ) (x : ℚ) := attachDen h (cutoffRun h x)

/-- A common polynomial for the two interfaces, including the public denominator. -/
def price (n : ℕ) := cutoffPrice n + 3*n + 6

theorem roundedDyadic_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    FitsQ (roundedDyadic h x) (price (w+h)) := by
  apply (attachDen_bound (roundedRun_bound hw h) (roundedRun_range h x).2).2.mono
  unfold price cutoffPrice
  omega

theorem cutoffDyadic_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    FitsQ (cutoffDyadic h x) (price (w+h)) := by
  apply (attachDen_bound (cutoffRun_bound hw h) (cutoffRun_range h x).2).2.mono
  unfold price
  omega

end CVPRelease.Coin
