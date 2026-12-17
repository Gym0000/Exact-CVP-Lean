import ExactCVP.ReleaseHeaderFeeHot

/-! # Boundary checks on the compiled images and their binary prices -/

namespace CVPRelease.HeaderFee.Boundary

open LinftySVP.Algorithm (Memory bits)
open ListHeaders (Args View Variant Side code)
open HotFrames (left right)

/-- Count the actual images at every relocation, including a pair of
nonempty slots in the two-call program. -/
theorem lengths (pc : ℕ) :
    (code .direct pc).length = 19 ∧ (code .left pc).length = 24 ∧
    (code .right pc).length = 24 ∧
    (TurnStack.image left.enter).length = 61 ∧ (TurnStack.image left.leave).length = 61 ∧
    (TurnStack.image right.enter).length = 32 ∧ (TurnStack.image right.leave).length = 31 ∧
    (HotFrames.program (HotFrames.Boundary.probe true) (HotFrames.Boundary.probe false)
      pc).length = 218 := by
  obtain ⟨a, b, c, d⟩ := HotFrames.lengths
  simp only [ListHeaders.length, HotFrames.program_length, TurnStack.length, a, b, c, d,
    HotFrames.Boundary.probe]
  decide

/-- Even width zero must pay for the return address. The warm price
attains the bound, independent of the unused view field. -/
theorem zero_width (matrix : ℕ) :
    let a : Args := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let d : View := ⟨matrix, 0, 0, 0⟩
    Sizes 0 0 0 a d 0 ∧ ListHeaders.price .direct 0 0 a d 0 = 1520 ∧
    ListHeaders.price .left 0 0 a d 0 = Head 0 ∧
    ListHeaders.price .right 0 0 a d 0 = Head 0 ∧ Head 0 = 1920 ∧ Over 0 = 1850 := by
  intro a d
  constructor
  · constructor
    · constructor <;> exact le_rfl
    all_goals exact le_rfl
  · have width : ListHeaders.width 0 0 a d = 0 := rfl
    have free : a.F = 0 := rfl
    simp only [ListHeaders.price, width, free, ListHeaders.ticks, Nat.zero_add, Nat.zero_max]
    decide

/-- The zero-width frame still pays 185 instruction charges. A discarded
word can be arbitrarily large even at this boundary. -/
theorem zero_frames (B C : ℕ) (junk : ℤ) :
    let s : Memory := Finsupp.single 158 junk
    HotFrames.Words 0 s ∧ HotFrames.wordBound 0 s = 0 ∧
      HotFrames.total 0 (HotFrames.wordBound 0 s) B C = B + C + 1850 := by
  intro s
  have zero (i : ℕ) (hi : i ≠ 158) : bits (s i) ≤ 0 := by
    have empty : s i = 0 := by simp [s, Ne.symm hi]
    exact (congrArg bits empty).le
  have words : HotFrames.Words 0 s := ⟨zero 257 (by decide), fun i _ => zero i⟩
  have eq : HotFrames.wordBound 0 s = 0 :=
    Nat.eq_zero_of_le_zero (wordBound_le words le_rfl)
  refine ⟨words, eq, ?_⟩
  rw [HotFrames.total_eq, eq]
  rfl

/-- Every pointer, the PC, the count and the magnitudes can simultaneously
be powers of two. In particular the negative field is measured in bits. -/
theorem binary_header (v : Variant) (k : ℕ) :
    let p := (2 : ℕ)^k
    let a : Args := ⟨p, p, p, p, p, p, p, p, -(p : ℤ), p, p, p⟩
    let d : View := ⟨p, p, p, p⟩
    ListHeaders.width 0 0 a d = 15 * (k + 1) ∧
    ListHeaders.price v 0 0 a d p ≤ Head (k + 1) := by
  intro p a d
  have size : p.size = k + 1 := Nat.size_pow
  have neg : bits (-(p : ℤ)) = k + 1 := by
    change (-(p : ℤ)).natAbs.size = _
    rw [Int.natAbs_neg, Int.natAbs_natCast, size]
  constructor
  · have pos : bits (p : ℤ) = k + 1 := size
    simp only [ListHeaders.width, ListHeaders.copyWidth, a, d, neg, pos, size, Nat.size_zero]
    omega
  · exact price_le_of_frontier v ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      (Nat.zero_le _) (Nat.zero_le _) size.le size.le
      ⟨size.le, size.le, size.le, size.le, size.le, neg.le, size.le, size.le⟩

/-- The old value at 158 can have arbitrarily many more bits than the
signed parent. At a power-of-two ceiling the overhead bound is exact. -/
theorem binary_frames (k B C : ℕ) (junk : ℤ) :
    let H := (2 : ℕ)^k
    let s : Memory := Finsupp.single 257 (-(H : ℤ)) + Finsupp.single 158 junk
    HotFrames.Words (k + 1) s ∧ HotFrames.wordBound H s = k + 1 ∧
    HotFrames.total H (HotFrames.wordBound H s) B C = B + C + Over (k + 1) := by
  intro H s
  have size : H.size = k + 1 := Nat.size_pow
  have link : bits (-(H : ℤ)) = k + 1 := by
    change (-(H : ℤ)).natAbs.size = _
    rw [Int.natAbs_neg, Int.natAbs_natCast, size]
  have words : HotFrames.Words (k + 1) s := by
    constructor
    · simpa [s] using link.le
    · intro i _ ne
      by_cases hi : i = 257
      · subst i
        simpa [s] using link.le
      · have z : s i = 0 := by simp [s, Ne.symm hi, Ne.symm ne]
        rw [z]
        exact Nat.zero_le _
  have eq : HotFrames.wordBound H s = k + 1 :=
    le_antisymm (wordBound_le words size.le) (size.ge.trans (le_max_right ..))
  refine ⟨words, eq, ?_⟩
  rw [HotFrames.total_eq, eq, TurnStack.cost, Over, two_mul]
  change B + C + (1 + 3 * H.size + (k + 1 + H.size + 3)^2) * 185 = _
  rw [size]
  rfl

open ListHeaders.Boundary.Rectangle (call tag scales)
open BasisGrid.Boundary.Rectangular (target)
open GridRAM.Boundary (sample)

/-- The original scale is 72. A nine-bit frontier suffices on the right,
whereas the shifted scale 576 forces ten bits on the left. -/
theorem shifted_scales (side : Side) :
    let W := ListHeaders.Boundary.atSide side 10 9
    let d := side.view 300 sample target tag
    d.D.size = ListHeaders.Boundary.atSide side 10 6 ∧
    ListHeaders.price side.variant 2 1 (side.args 265 300 2 1 call) d 17 ≤ Head W := by
  intro W d
  have scale := (scales side).2
  constructor
  · change (CVPBase.Distance.denominator sample (side.query sample target tag)).size = _
    rw [scale]
    cases side <;> decide
  · apply hot_price_le (A := sample) (t := target) (w := tag) (side := side)
      (c := call) (p := 265) (f := 300)
    case hd => rw [scale]; cases side <;> decide
    all_goals cases side <;> decide

/-- A 4097-bit absolute address, with both concrete scalar budgets. -/
theorem large_address (v : Variant) (B C : ℕ) (junk : ℤ) :
    let p := (2 : ℕ)^4096
    let a : Args := ⟨p, p, p, p, p, p, p, p, -(p : ℤ), p, p, p⟩
    let s : Memory := Finsupp.single 257 (-(p : ℤ)) + Finsupp.single 158 junk
    p.size = 4097 ∧ ListHeaders.price v 0 0 a ⟨p, p, p, p⟩ p ≤ 130551955752 ∧
    Over 4097 = 12432573685 ∧
      HotFrames.total p (HotFrames.wordBound p s) B C = B + C + 12432573685 := by
  dsimp only
  rw [Nat.size_pow]
  exact ⟨rfl, (binary_header v 4096).2, rfl, (binary_frames 4096 B C junk).2.2⟩

#print axioms lengths
#print axioms zero_width
#print axioms zero_frames
#print axioms binary_header
#print axioms binary_frames
#print axioms shifted_scales
#print axioms large_address

end CVPRelease.HeaderFee.Boundary
