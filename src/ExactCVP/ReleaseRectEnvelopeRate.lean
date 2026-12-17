import ExactCVP.ReleaseRectEnvelopePrefix

/-! # Uniform rates including the cost of a fully spent online balance -/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Cost Schedule HasRate Fits block gamma expTwo expTwo_le expTwo_sub expTwo_add)
open LinftySVP.Algorithm (Program)
open LinkRate (const_rate scale_rate mul_zero_rate)
open VoteRate (power_rate)

variable {N M G W P U : Cost} {c : Schedule} {ρ δ : ℝ}

/-- This version also permits a call rank different from the original
rank. In particular, no rate for the *value* of the old pointer is used. -/
theorem bits_of_rank (c : Schedule) (hn : HasRate N 0) (hm : HasRate M 0)
    (hg : HasRate G 0) (hw : HasRate W 0) (hu : HasRate U 0) :
    HasRate (fun i j => cursorBits c (N i j) (M i j) (G i j) (W i j) (U i j)) 0 := by
  have count : HasRate (fun i j => (Meter.limit c (N i j)).size) 0 :=
    (hn.add (const_rate 10)).mono fun _ _ => count_size ..
  have r := ((hn.add hg).add hw).add (const_rate 3)
  have prod := (scale_rate 3 (hn.add (const_rate 10))).add
    (scale_rate 12 ((hn.add hm).add (const_rate 1)))
  have cap : HasRate (fun i j => (capacity c (N i j) (M i j) (G i j) (W i j)).size) 0 :=
    (((prod.add (scale_rate 6 r)).add hn).add (const_rate 46)).mono fun _ _ => capacity_size ..
  simp only [cursorBits_eq]
  exact ((hu.add count).add cap).add (const_rate 1)

private theorem search_of_rank (K len : ℕ) {R A : Cost}
    (hn : HasRate N 0) (hm : HasRate M 0) (hr : HasRate R 0) (ha : HasRate A 0) :
    HasRate (fun i j => search K (R i j) (N i j) (M i j) (A i j) len) 0 := by
  have arena := Arena.width_rate ha hr
  have scale := (((scale_rate 2 hr).add (scale_rate 2 arena)).add ha).add (const_rate 12)
  have fill := mul_zero_rate ((const_rate 184).add (scale_rate 920 (power_rate scale 2)))
    (hm.add (const_rate 1))
  have stride : HasRate (fun i j => VerifyBlock.bitCount (M i j)) 0 :=
    hm.mono fun _ _ => by rw [VerifyBlock.bitCount_eq]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have side : HasRate (fun i j => block (N i j) + 1) 0 :=
    (hn.add (const_rate 1)).mono fun _ _ => Nat.add_le_add_right (Nat.div_le_self ..) 1
  have guest := SignedRAM.factor_rate (((scale_rate 2 hr).add (const_rate 2)).add stride)
    ((scale_rate 2 arena).add (const_rate 4)) (ha.add (const_rate 9)) side K len
  have addr := (((scale_rate 8 arena).add ha).add (const_rate (16*len))).add (const_rate 861)
  have update := mul_zero_rate (((const_rate 1).add (scale_rate 3 addr)).add
    (power_rate (((scale_rate 2 hr).add addr).add (const_rate 6)) 2))
      ((scale_rate 14 hm).add (const_rate 45))
  exact (controls_rate hr ha).add ((fill.add guest).add update)

/-- All arguments other than the fixed schedule, solver constant and
guest text may vary with the original rank and input length. P and U
are upper bounds in bits. -/
theorem unit_rate_of_rank (c : Schedule) (K : ℕ) (Z : Program)
    (hn : HasRate N 0) (hm : HasRate M 0) (hg : HasRate G 0)
    (hw : HasRate W 0) (hp : HasRate P 0) (hu : HasRate U 0) :
    HasRate (fun i j => Unit c K Z (N i j) (M i j) (G i j) (W i j) (P i j) (U i j)) 0 := by
  have bits := bits_of_rank c hn hm hg hw hu
  have ha := ((((bits.add (scale_rate 4 hn)).add hm).add hp).add
    (const_rate (GroupSlice.magnitudeBits (1008 + 16*Z.length)))).add (const_rate 50)
  have r := ((hn.add hg).add hw).add (const_rate 3)
  have linear := (const_rate 1).add (scale_rate 3 ha)
  have first := mul_zero_rate (linear.add (power_rate ((hn.add ha).add (const_rate 3)) 2))
    ((const_rate 33).add (scale_rate 6 hn))
  have last := mul_zero_rate (linear.add (power_rate ((hw.add ha).add (const_rate 6)) 2))
    (scale_rate 39 (hn.add (const_rate 1)))
  exact (first.add last).add (search_of_rank K Z.length hn hm r ha)

/-- The initial frontier and entry site may be arbitrarily large
numbers subject solely to rate-zero bit lengths. -/
theorem unit_rate_bits (c : Schedule) (K : ℕ) (Z : Program) {pc base : Cost}
    (hn : HasRate N 0) (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0)
    (hp : HasRate (fun i j => (pc i j).size) 0)
    (hu : HasRate (fun i j => (base i j).size) 0) :
    HasRate (fun i j => Unit c K Z (N i j) (M i j) (G i j) (W i j)
      (pc i j).size (base i j).size) 0 :=
  unit_rate_of_rank c K Z hn hm hg hw hp hu

/-- The budget loses at most a factor two to the floor of the hot rank. -/
theorem meter_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => Meter.limit c n) (1 - gamma c) := by
  refine ⟨0, fun η hη => ⟨1024, by decide, fun n _ => ?_⟩⟩
  have le : (n : ℝ) - CVP.Parameters.hot c n ≤ (1 - gamma c + η)*n + 1 := by
    linarith only [(fit.floor_hot n).2, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
  have bound := expTwo_le le
  rw [expTwo_add, show expTwo 1 = 2 by simp [expTwo]] at bound
  change (Meter.limit c n : ℝ) ≤ _
  simp only [pow_zero, mul_one, Meter.limit, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← expTwo_sub (fit.integer n).hot_le]
  linarith only [bound]

theorem total_rate (fit : Fits c ρ δ) (K : ℕ) (Z : Program)
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0)
    (hp : HasRate P 0) (hu : HasRate U 0) :
    HasRate (fun n j => total c K Z n (M n j) (G n j) (W n j) (P n j) (U n j))
      (1 - gamma c) :=
  mul_zero_rate (meter_rate fit) (scale_rate 2 (unit_rate c K Z hm hg hw hp hu))

/-- Uniform rate of the actual sums for any family of histories,
without a common list of groups or a success condition. -/
theorem history_rate (fit : Fits c ρ δ) (K : ℕ) (Z : Program) {T : ℕ → ℕ}
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0)
    (hp : HasRate P 0) (hu : HasRate U 0)
    (host : ℕ → ℕ → Program) (xs : ∀ n j,
      List (Visit (host n j) Z T c K n (M n j) (G n j) (W n j) (P n j)))
    (path : ∀ n j, ∃ base last, base.size ≤ U n j ∧ Chain base (xs n j) last)
    (ok : ∀ n j, spent (xs n j) ≤ Meter.limit c n) :
    HasRate (fun n j => ((xs n j).map Visit.bill).sum) (1 - gamma c) ∧
    HasRate (fun n j => ((xs n j).map Visit.ticks).sum) (1 - gamma c) ∧
    HasRate (fun n j => ((xs n j).map Visit.elapsed).sum) (1 - gamma c) ∧
    HasRate (fun n j => ((xs n j).map Visit.peakGrowth).sum) (1 - gamma c) := by
  have bills : HasRate (fun n j => ((xs n j).map Visit.bill).sum) (1 - gamma c) := by
    refine (total_rate fit K Z hm hg hw hp hu).mono fun n j => ?_
    obtain ⟨_, _, start, chain⟩ := path n j
    exact (aggregate start chain (ok n j)).2.2.1
  have times : HasRate (fun n j => ((xs n j).map Visit.elapsed).sum) (1 - gamma c) :=
    bills.mono fun n j => (Nat.le_add_right ..).trans (actual (xs n j)).2.1
  exact ⟨bills, bills.mono fun n j => (Nat.le_add_right ..).trans (actual (xs n j)).1, times,
    (scale_rate 2 times).mono fun n j => (actual (xs n j)).2.2⟩

#print axioms bits_of_rank
#print axioms search_of_rank
#print axioms unit_rate_of_rank
#print axioms unit_rate_bits
#print axioms meter_rate
#print axioms total_rate
#print axioms history_rate

end CVPRelease.RectEnvelope
