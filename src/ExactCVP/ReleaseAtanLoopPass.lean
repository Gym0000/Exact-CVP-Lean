import ExactCVP.ReleaseAtanLoopWidths

/-!
# A charged arctangent pass

At loop entry the five data words represent the prefix already consumed.
The other live words are the remaining count, square and three constants.
No invariant is imposed on the two temporary products or the control cell.
-/

namespace CVPRelease.AtanLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

variable {w : Window} {m : Memory} {c : ℤ} {k B : ℕ}

/-- The complete live set at a loop head, including the saved square. -/
def Ready (m : Memory) (c : ℤ) (a : Atan) (j : ℕ) : Prop :=
  FieldsAt m a ∧ m 25 = (j : ℤ) ∧ m 26 = c * c ∧ m 27 = 0 ∧ m 28 = 1 ∧ m 29 = 2

theorem Ready.control {a : Atan} {j : ℕ} (h : Ready m c a j) :
    Ready (m.update ctl 1) c a j := by
  change Ready (m.update 256 1) c a j
  simpa [Ready, FieldsAt, Finsupp.update_apply] using h

theorem init_run (room : ctl < w.hi) (hc : m 200 = c) (hk : m 201 = (k : ℤ))
    (wc : bits c ≤ (w.env 0).width) (wk : bits (k : ℤ) ≤ (w.env 0).width) :
    Runs w (block initOps) m 10 passRegs (fun u => Ready u c (.start c) k) := by
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := literal_word room (n := 1) (by decide)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := literal_word room (n := 2) (by decide)
  change addressBits k ≤ (w.env 0).width at wk
  change 256 < w.hi at room
  apply Runs.block
  · simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, hc, hk, w0, w1, w2, wc, wk]
    omega
  · simp [initOps, writesIn, Named.Op.lower, Op.writeAddress, mem_passRegs]
  · simp [Ready, FieldsAt, Atan.start, initOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, hc, hk]

/-- The two products in 30 and 31 are formed from the old state. All nine
instructions, including the decrement, are charged here. -/
theorem step_run {a : Atan} {j : ℕ} (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (wc : bits c ≤ B) (wa : FieldBits B a) (wj : bits ((j + 1 : ℕ) : ℤ) ≤ B)
    (ready : Ready m c a (j+1)) :
    Runs w (block stepOps) m 9 passRegs (fun u => Ready u c (a.step c) j) := by
  obtain ⟨⟨num, den, power, odd, sign⟩, count, square, zero, one, two⟩ := ready
  have tmp := stepWords width wc wa
  have small : B ≤ (w.env 0).width := by omega
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := literal_word room (n := 1) (by decide)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := literal_word room (n := 2) (by decide)
  have wcount : bits ((j : ℤ) + 1) ≤ (w.env 0).width := by simpa using wj.trans small
  change 256 < w.hi at room
  apply Runs.block
  · simp [stepOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, num, den, power, odd, sign,
      count, square, zero, one, two, w0, w1, w2, wcount, wa.num.trans small,
      wa.den.trans small, wa.power.trans small, wa.odd.trans small, wa.sign.trans small,
      tmp.square, tmp.factor, tmp.signed, tmp.scaled]
    omega
  · simp [stepOps, writesIn, Named.Op.lower, Op.writeAddress, mem_passRegs]
  · simp [Ready, FieldsAt, Atan.step, stepOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, num, den, power, odd, sign, count, square, zero, one, two]

/-- A pass returns all five fields, a zero counter and the live constants.
The counter is a numeric word. Its width follows from the odd field at exit. -/
theorem atan_ready (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (bounds : PassBits B c k) (hc : m 200 = c) (hk : m 201 = (k : ℤ)) :
    Runs w atanText m (atanTicks k) passRegs (fun u => Ready u c (atan c k) 0) := by
  have small : B ≤ (w.env 0).width := by omega
  have head := init_run room hc hk (bounds.arg.trans small) ((bounds.count le_rfl).trans small)
  have ticks : atanTicks k = 10 + (k * (9 + 3) + 3) := by unfold atanTicks; omega
  rw [ticks]
  apply head.seq_same
  intro u _ start
  let I (j : ℕ) (v : Memory) := j ≤ k ∧ Ready v c (atan c (k-j)) j
  have init : I k u := ⟨le_rfl, by simpa [atan] using start⟩
  apply Runs.whilePos (I := I) (ticks := 9) room (Finset.mem_insert_self ..) init
  · intro j v h
    change (0 < v 25 ↔ j ≠ 0) ∧ bits (v 25) ≤ _
    rw [h.2.2.1]
    exact ⟨by omega, (bounds.count h.1).trans small⟩
  · intro j v h
    have edge : k - j = (k - (j + 1)) + 1 := by have := h.1; omega
    have round := step_run room width bounds.arg (bounds _ (Nat.sub_le k (j+1)))
      (bounds.count h.1) h.2
    apply round.result
    intro z _ next
    refine ⟨(Nat.le_succ j).trans h.1, ?_⟩
    rw [edge, atan]
    exact next.control
  · intro v h
    exact (show Ready v c (atan c k) 0 from h.2).control

/-- Generic pass ABI. Apart from 200 and 201 every entry word is arbitrary.
The returned frame includes the input parameters and the wrapper's saved pair. -/
theorem atan_run (room : ctl < w.hi) (width : 3 * B ≤ (w.env 0).width)
    (bounds : PassBits B c k) (hc : m 200 = c) (hk : m 201 = (k : ℤ)) :
    Runs w atanText m (atanTicks k) passRegs (fun u => FieldsAt u (atan c k)) :=
  (atan_ready room width bounds hc hk).result fun _ _ h => h.1

end CVPRelease.AtanLoop
