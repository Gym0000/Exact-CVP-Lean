import ExactCVP.ReleaseSetupWidth

/-! # Integer identities and common data widths for the sampler header -/

namespace CVPRelease.Setup

open GDD.Sampling
open SamplingABI (b T lo count indexSize blockSize tapeSize)
open ScalarBounds (ratBits radius lower upper nearest attempts coinBits)

/-- Magnitude bits for data, separate from the caller's address width. -/
def wordBound (w p : ℕ) := w + 6 * p + 80

variable {q c : ℚ} {w p : ℕ}

/-- The subtracted endpoints already give a nonnegative predecessor.
In particular the RAM never needs a saturating subtraction instruction. -/
theorem endpoint_gap (q c : ℚ) (p : ℕ) :
    upper c (radius q p) - lo q c p = ((count q c p - 1 : ℕ) : ℤ) ∧
    upper c (radius q p) - lo q c p + 1 = (count q c p : ℤ) := by
  have hb : 0 < b q := by rw [b, ScalarBounds.width_def]; positivity
  have ht : 0 < T p := Nat.succ_pos _
  have hm := scalarMode_mem_window (.shifted c) hb ht
  have order := hm.2.1.trans hm.2.2
  change upper c (scalarRadius (b q) (T p)) - lo q c p = _ ∧
    upper c (scalarRadius (b q) (T p)) - lo q c p + 1 = _
  rw [ScalarBounds.upper_eq, lo, ScalarBounds.lower_eq, count, Scalar.count_eq,
    scalarWindowCount]
  omega

theorem width_size (hw : ratBits q ≤ w) : (b q).size ≤ w + 1 := by
  rw [b, ScalarBounds.width_def, Nat.size_pow]
  have := ScalarBounds.widthShift_le hw
  omega

theorem radius_size (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) :
    (radius q p).size ≤ w + p + 4 := by
  rw [ScalarBounds.radius_eq hq]
  exact (ScalarBounds.radius_size hq hw hp).trans (by omega)

theorem cells_size (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (c : ℚ) :
    (count q c p).size ≤ w + p + 5 := by
  have hs := ScalarBounds.count_size (.shifted c) hq hw hp
  rw [ScalarBounds.scalarBudgetT_eq] at hs
  rw [SamplingABI.count_eq hq]
  omega

theorem index_eq (q c : ℚ) (p : ℕ) :
    indexSize q c p = (count q c p - 1).size := ScalarBounds.clog_two_eq_size _

theorem index_le (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (c : ℚ) :
    indexSize q c p ≤ w + p + 5 := by
  rw [index_eq]
  exact (Nat.size_le_size (Nat.sub_le _ _)).trans (cells_size hq hw hp c)

theorem coin_eq (p : ℕ) : SamplingABI.h p = p + 5 + (attempts p - 1).size := by
  rw [SamplingABI.h, coinBits, ScalarBounds.bits_eq_size]

theorem coin_le (hp : 1 ≤ p) : SamplingABI.h p ≤ 3 * p + 37 := by
  rw [SamplingABI.h, ← ScalarBounds.scalarBudgetCoinBits_eq]
  exact ScalarBounds.scalarBudgetCoinBits_le hp

theorem block_le (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (c : ℚ) :
    blockSize q c p ≤ w + 4 * p + 42 := by
  rw [blockSize]
  have := index_le hq hw hp c
  have := coin_le hp
  omega

/-- The full tape length fits the data width even after the last multiplication. -/
theorem tape_size (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (c : ℚ) :
    (tapeSize q c p).size ≤ wordBound w p :=
  (ScalarBounds.size_mul (ScalarBounds.attempts_size hp)
    ((size_self _).trans (block_le hq hw hp c))).trans (by unfold wordBound; omega)

/-- Bound all seven outputs, including destinations that are never read back. -/
theorem header_bits {m : LinftySVP.Algorithm.Memory} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) (header : SamplingABI.Header m q c p)
    (i : ℕ) (hi : 230 ≤ i) (hj : i ≤ 236) :
    LinftySVP.Algorithm.bits (m i) ≤ wordBound w p := by
  have hm := ScalarBounds.mode_magnitude c
  have mn := (Nat.size_le_size hm).trans (ScalarBounds.ratBits_le.mp hc).1
  have hl := (ScalarBounds.endpoint_signedBits hq hw hc hp).1
  rw [ScalarBounds.signedBits_eq, ScalarBounds.scalarBudgetT_eq] at hl
  have hs := cells_size hq hw hp c
  have ix := (size_self _).trans (index_le hq hw hp c)
  have co := (size_self _).trans (coin_le hp)
  have ca := ScalarBounds.attempts_size hp
  have ts := tape_size hq hw hp c
  change (m i).natAbs.size ≤ _
  interval_cases i
  · rw [header.mode, ScalarBounds.nearest_eq]
    unfold wordBound
    omega
  · rw [header.lower, SamplingABI.lo_eq hq]
    unfold wordBound
    omega
  · rw [header.cells, Int.natAbs_natCast]
    unfold wordBound
    omega
  · rw [header.indexBits, Int.natAbs_natCast]
    unfold wordBound
    omega
  · rw [header.coinBits, Int.natAbs_natCast]
    unfold wordBound
    omega
  · rw [header.attempts, Int.natAbs_natCast]
    unfold wordBound
    omega
  · rw [header.total, Int.natAbs_natCast]
    exact ts

end CVPRelease.Setup
