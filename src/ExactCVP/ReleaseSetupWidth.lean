import ExactCVP.ReleaseSetupCounters

/-!
# Width from the reduced numerator and denominator

The division in the first block gives the predecessor of the positive
ceiling. It may be zero even for a nonzero input. Only its binary size
is used in forming the exponent.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open ScalarBounds (ratBits widthShift)

/-- The actual nonnegative value submitted to the first bit counter. -/
def predecessor (q : ℚ) := (q.num.natAbs - 1) / q.den

def quotientOps : Ops :=
  [.const r[22] 1, .sub r[20] r[220] r[22], .ediv r[20] r[20] r[221]]

def shiftOps : Ops :=
  [.const r[22] 1, .add r[20] r[21] r[22], .const r[22] 2, .ediv r[20] r[20] r[22]]

def widthText : Text :=
  .seq (block quotientOps) (.seq sizeText (.seq (block shiftOps) powText))

variable {W : Window} {m : Memory} {q c : ℚ} {p w : ℕ}

theorem predecessor_size (hw : ratBits q ≤ w) : (predecessor q).size ≤ w :=
  (Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).trans
    (ScalarBounds.ratBits_le.mp hw).1

theorem predecessor_cast (hq : 0 < q) :
    (predecessor q : ℤ) = (q.num - 1) / (q.den : ℤ) := by
  have pos := Rat.num_pos.mpr hq
  have hn : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr pos.ne'
  rw [predecessor, Int.natCast_ediv, Int.natCast_sub hn, Int.natAbs_of_nonneg pos.le,
    Int.natCast_one]

theorem quotient_run (room : 256 < W.hi) (wide : w + 2 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (input : SamplingABI.Input m q c p) :
    Runs W (block quotientOps) m 3 loopWrites (fun u => u 20 = (predecessor q : ℤ)) := by
  obtain ⟨hn, hd⟩ := ScalarBounds.ratBits_le.mp hw
  change bits q.num ≤ w at hn
  have one : bits (1 : ℤ) ≤ w + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have sub := LinftySVP.Random.bits_sub_le _ _ (hn.trans (Nat.le_succ _)) one
  refine Runs.block quotientOps ?_ ?_ ?_
  · simp [quotientOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, input.qnum, input.qden,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [quotientOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
  · simp [quotientOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      input.qnum, input.qden, predecessor_cast hq]

theorem shift_run (room : 256 < W.hi) (wide : w + 2 ≤ (W.env 0).width)
    (hw : ratBits q ≤ w) (val : m 21 = ((predecessor q).size : ℤ)) :
    Runs W (block shiftOps) m 4 loopWrites (fun u => u 20 = (widthShift q : ℤ)) := by
  have hs := (size_self _).trans (predecessor_size hw)
  have one : bits (1 : ℤ) ≤ w + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have two : bits (2 : ℤ) ≤ w + 2 := by exact Nat.add_le_add_right (Nat.zero_le w) 2
  have add := LinftySVP.Random.bits_add_le _ _ (show bits ((predecessor q).size : ℤ) ≤ w + 1
    from hs.trans (Nat.le_succ _)) one
  refine Runs.block shiftOps ?_ ?_ ?_
  · simp [shiftOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, val, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [shiftOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
  · simp [shiftOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      val, widthShift, ScalarBounds.bits_eq_size, predecessor]

/-- The only external reads are the two words of the squared width. -/
theorem width_run (room : 256 < W.hi) (wide : w + 2 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (input : SamplingABI.Input m q c p) :
    Runs W widthText m (13 * w + 15) loopWrites (fun u => u 21 = (SamplingABI.b q : ℤ)) := by
  have hs := predecessor_size hw
  have he := ScalarBounds.widthShift_le hw
  have large : 2 ≤ (W.env 0).width := by omega
  have path := (quotient_run room wide hq hw input).seq_same
    (fun _ _ v => (size_run room large (hs.trans (by omega)) v).seq_same
      (fun _ _ z => (shift_run room wide hw z).seq_same
        (fun _ _ a => pow_run room large (by omega : widthShift q + 1 ≤ (W.env 0).width) a)))
  exact path.mono (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

end CVPRelease.Setup
