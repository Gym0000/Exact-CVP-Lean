import ExactCVP.ReleaseAtanLoopPass

/-!
# Two calls to the same fixed pass

The first call preserves the count in 201. The second call preserves the
saved words in 47 and 48. The frame proofs below use the smaller pass write
set before extending it to the wrapper write set.
-/

namespace CVPRelease.AtanLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

variable {w : Window} {m : Memory} {j k B : ℕ} {a b : Atan}

/-- First call setup. The only incoming word read by this block is 202. -/
theorem first_run (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (h : PassBits B 5 (2 * (j+1))) (input : m 202 = (j : ℤ)) :
    Runs w (block firstOps) m 4 piRegs
      (fun u => u 200 = 5 ∧ u 201 = ((2 * (j+1) : ℕ) : ℤ)) := by
  have small : B ≤ (w.env 0).width := by omega
  have wj : addressBits j ≤ (w.env 0).width := (h.count (by omega : j ≤ _)).trans small
  have wplus : bits ((j : ℤ) + 1) ≤ (w.env 0).width := by
    simpa using (h.count (by omega : j+1 ≤ _)).trans small
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := literal_word room (n := 1) (by decide)
  have w5 : bits (5 : ℤ) ≤ (w.env 0).width := h.arg.trans small
  change 256 < w.hi at room
  apply Runs.block
  · simp [firstOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, input, wj, wplus, w1, w5]
    omega
  · simp [firstOps, writesIn, Named.Op.lower, Op.writeAddress, mem_piRegs]
  · simp [firstOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, input, two_mul]

/-- Second call setup. Old scratch is irrelevant, including the old square in 26. -/
theorem second_run (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (ha : FieldBits B a) (wk : bits (k : ℤ) ≤ B)
    (fields : FieldsAt m a) (count : m 201 = (k : ℤ)) :
    Runs w (block secondOps) m 6 piRegs
      (fun u => u 200 = 239 ∧ u 201 = ((k+1 : ℕ) : ℤ) ∧ u 47 = a.num ∧ u 48 = a.den) := by
  have small : B ≤ (w.env 0).width := by omega
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := literal_word room (n := 1) (by decide)
  have w239 : bits (239 : ℤ) ≤ (w.env 0).width := literal_word room (n := 239) (by decide)
  have wc : addressBits k ≤ (w.env 0).width := wk.trans small
  change 256 < w.hi at room
  apply Runs.block
  · simp [secondOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, fields.1, fields.2.1, count,
      ha.num.trans small, ha.den.trans small, w0, w1, w239, wc]
    omega
  · simp [secondOps, writesIn, Named.Op.lower, Op.writeAddress, mem_piRegs]
  · simp [secondOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      fields.1, fields.2.1, count]

/-- The full numerator and denominator are written as signed integers. -/
theorem combine_run (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (large : 6 ≤ B) (ha : FieldBits B a) (hb : FieldBits B b)
    (left : m 47 = a.num) (right : m 48 = a.den) (fields : FieldsAt m b) :
    Runs w (block combineOps) m 8 piRegs
      (fun u => PairAt u (16*a.num*b.den - 4*b.num*a.den, a.den*b.den)) := by
  have small : B ≤ (w.env 0).width := by omega
  have wc := combineWords width large ha hb
  have w16 : bits (16 : ℤ) ≤ (w.env 0).width := literal_word room (n := 16) (by decide)
  have w4 : bits (4 : ℤ) ≤ (w.env 0).width := literal_word room (n := 4) (by decide)
  change 256 < w.hi at room
  apply Runs.block
  · simp [combineOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, fields.1, fields.2.1, left, right,
      ha.num.trans small, ha.den.trans small, hb.num.trans small, hb.den.trans small,
      w16, w4, wc.left, wc.right, wc.leftCross, wc.rightCross]
    omega
  · simp [combineOps, writesIn, Named.Op.lower, Op.writeAddress, mem_piRegs]
  · simp [PairAt, combineOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      fields.1, fields.2.1, left, right]

/-- The base 239 is itself the initial power, so the two passes already
provide enough headroom for the factors 16 and 4 and the subtraction. -/
theorem large_of_239 (h : PassBits B 239 k) : 6 ≤ B :=
  le_trans (show 6 ≤ bits (239 : ℤ) by decide) h.arg

theorem piRatio_bits {W : ℕ} (width : 3 * B ≤ W)
    (h5 : PassBits B 5 (2*(j+1))) (h239 : PassBits B 239 (2*(j+1)+1)) :
    bits (piRatio j).1 ≤ W ∧ bits (piRatio j).2 ≤ W := by
  have wc := combineWords width (large_of_239 h239) (h5 _ le_rfl) (h239 _ le_rfl)
  exact ⟨wc.num, wc.den⟩

/-- Machin ABI. The first count is set from the index at run time, and the
second is obtained by a charged increment. Only 202 has an entry condition. -/
theorem piRatio_run (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (h5 : PassBits B 5 (2*(j+1))) (h239 : PassBits B 239 (2*(j+1)+1))
    (input : m 202 = (j : ℤ)) :
    Runs w piText m (piTicks j) piRegs (fun u => PairAt u (piRatio j)) := by
  let n := 2 * (j+1)
  have ticks : piTicks j = 4 + (atanTicks n + (6 + (atanTicks (n+1) + 8))) := by
    unfold piTicks atanTicks n
    omega
  rw [ticks]
  apply (first_run room width h5 input).seq_same
  rintro u _ ⟨c5, count⟩
  have first : Runs w atanText u (atanTicks n) piRegs
      (fun v => FieldsAt v (atan 5 n) ∧ v 201 = (n : ℤ)) :=
    (atan_run room width h5 c5 count).mono passRegs_subset le_rfl fun _ fr hv =>
      ⟨hv, (fr 201 (by simp [mem_passRegs])).trans count⟩
  apply first.seq_same
  rintro v _ ⟨fields, savedCount⟩
  apply (second_run room width (h5 _ le_rfl) (h5.count le_rfl) fields savedCount).seq_same
  rintro x _ ⟨c239, count', num, den⟩
  have second : Runs w atanText x (atanTicks (n+1)) piRegs
      (fun y => FieldsAt y (atan 239 (n+1)) ∧ y 47 = (atan 5 n).num ∧ y 48 = (atan 5 n).den) :=
    (atan_run room width h239 c239 count').mono passRegs_subset le_rfl fun _ fr hy =>
      ⟨hy, (fr 47 (by simp [mem_passRegs])).trans num,
        (fr 48 (by simp [mem_passRegs])).trans den⟩
  apply second.seq_same
  rintro y _ ⟨fields', num', den'⟩
  exact combine_run room width (large_of_239 h239) (h5 _ le_rfl) (h239 _ le_rfl)
    num' den' fields'

end CVPRelease.AtanLoop
