import ExactCVP.ReleaseVarianceRAMText

/-! # Measuring canonical signed pairs without a supplied maximum -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


variable {W : Window} {m : Memory} {B a b : ℕ}

/-- Zero follows the nonpositive arm and produces magnitude zero. -/
theorem magnitude_run {z : ℤ} (room : 256 < W.hi) (val : m 20 = z)
    (zero : m 22 = 0) (fit : bits z ≤ (W.env 0).width) :
    Runs W magnitude m 4 Setup.loopWrites (fun u => u 20 = (z.natAbs : ℤ)) := by
  have wd : bits (m 20) ≤ (W.env 0).width := val ▸ fit
  by_cases h : 0 < m 20
  · have tr := (Build.Trace.skip W Setup.loopWrites m).ifPos (r := r[20])
      (b := .atom (.sub r[20] r[22] r[20])) h room wd
    exact ⟨_, _, tr.steps, by decide, by omega, tr.frame, tr.writes⟩
  · have wz : bits (m 22) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
    have op := Build.sub_run (m := m) r[20] r[22] r[20] room (E := Setup.loopWrites)
      (by decide) wz wd
    have tr := op.ifNonpos (r := r[20]) (a := .skip) h room wd (by decide)
    refine ⟨_, _, tr.steps, le_rfl, ?_, tr.frame, tr.writes⟩
    change ((m.update 20 (m 22 - m 20)).update 256 1) 20 = _
    simp [Finsupp.update_apply, zero, val, abs_of_nonpos (show z ≤ 0 by omega)]

theorem raise_run (room : 256 < W.hi) (init : m 212 = (a : ℤ))
    (diff : m 22 = (b : ℤ) - a) (wa : bits (m 212) ≤ (W.env 0).width)
    (wd : bits (m 22) ≤ (W.env 0).width) :
    Runs W raiseMax m 3 countWrites (fun u => u 212 = ((max a b : ℕ) : ℤ)) := by
  by_cases pos : 0 < m 22
  · have op := Build.add_run (m := m) r[212] r[212] r[22] room (E := countWrites)
      (by decide) wa wd
    have tr := op.ifPos (r := r[22]) (b := .skip) pos room wd
    refine ⟨_, _, tr.steps, by decide, ?_, tr.frame, tr.writes⟩
    change (m.update 212 (m 212 + m 22)) 212 = _
    simp [Finsupp.update_apply]
    omega
  · have tr := (Build.Trace.skip W countWrites m).ifNonpos (r := r[22])
      (a := .atom (.add r[212] r[212] r[22])) pos room wd (by decide)
    refine ⟨_, _, tr.steps, le_rfl, ?_, tr.frame, tr.writes⟩
    change (m.update 256 1) 212 = _
    simp [Finsupp.update_apply]
    omega

theorem compare_run (room : 256 < W.hi) (wide : B+2 ≤ (W.env 0).width)
    (init : m 212 = (a : ℤ)) (value : m 21 = (b : ℤ)) (ha : a ≤ B) (hb : b ≤ B) :
    Runs W compareText m 4 countWrites (fun u => u 212 = ((max a b : ℕ) : ℤ)) := by
  have wa : bits (m 212) ≤ B := by rw [init]; exact (Setup.size_self a).trans ha
  have wb : bits (m 21) ≤ B := by rw [value]; exact (Setup.size_self b).trans hb
  have wd := LinftySVP.Random.bits_sub_le _ _ wb wa
  have op := Build.sub_run (m := m) r[22] r[21] r[212] room (E := countWrites)
    (by decide) (wb.trans (by omega)) (wa.trans (by omega))
  let u := m.update 22 (m 21 - m 212)
  have first : Runs W (.atom (.sub r[22] r[21] r[212])) m 1 countWrites (fun s => s = u) :=
    ⟨_, _, op.steps, le_rfl, rfl, op.frame, op.writes⟩
  apply first.seq_same (j := 3)
  rintro _ _ rfl
  have keep : u 212 = m 212 := by simp [u, Finsupp.update_apply]
  have sub : u 22 = m 21 - m 212 := by simp [u]
  exact raise_run room (keep.trans init) (by rw [sub, value, init])
    (by rw [keep]; omega) (by rw [sub]; omega)

/-- A genuine halving loop followed by a comparison, with a uniform tick allowance. -/
theorem count_run {n : ℕ} (room : 256 < W.hi) (wide : B+2 ≤ (W.env 0).width)
    (init : m 212 = (a : ℤ)) (value : m 20 = (n : ℤ)) (ha : a ≤ B) (hn : n.size ≤ B) :
    Runs W countText m (countTicks B) countWrites (fun u =>
      u 212 = ((max a n.size : ℕ) : ℤ)) := by
  have size := Setup.size_run room (by omega) (hn.trans (by omega)) value
  have path := size.seq (j := 4) (fun u fr v =>
    compare_run room wide ((fr 212 (by decide)).trans init) v ha hn)
  exact path.mono (by decide) (by unfold countTicks; omega) (fun _ _ h => h)

theorem restore_run {n : ℕ} (room : 256 < W.hi) (value : m 23 = (n : ℤ))
    (hn : n.size ≤ (W.env 0).width) :
    Runs W (block restoreOps) m 2 Setup.loopWrites (fun u => u 20 = (n : ℤ)) := by
  apply Runs.block restoreOps
  · simp [restoreOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, value, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [restoreOps, writesIn, Named.Op.lower, writeAddress, Setup.loopWrites]
  · simp [restoreOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, value]

/-- The two fields are measured separately after normalization and storage. -/
theorem measure_run {q : ℚ} (room : 256 < W.hi) (wide : B+2 ≤ (W.env 0).width)
    (init : m 212 = (a : ℤ)) (ha : a ≤ B) (num : m 20 = q.num)
    (den : m 23 = (q.den : ℤ)) (zero : m 22 = 0) (hq : ratBits q ≤ B) :
    Runs W measure m (measureTicks B) countWrites (fun u =>
      u 212 = ((max a (ratBits q) : ℕ) : ℤ)) := by
  obtain ⟨hn, hd⟩ := ScalarBounds.ratBits_le.mp hq
  unfold measure measureTicks
  have magRun := magnitude_run room num zero (hn.trans (by omega))
  rw [show countWrites = Setup.loopWrites ∪ countWrites by unfold countWrites; simp]
  apply magRun.seq
  intro v f mag
  have af := f 212 (by decide)
  -- The sign test only writes 20 and the compiler's transfer cell.
  have start : v 212 = (a : ℤ) := af.trans init
  apply (count_run room wide start mag ha hn).seq_same
  intro u g first
  have val := (g 23 (by decide)).trans ((f 23 (by decide)).trans den)
  have back := restore_run room val (hd.trans (by omega))
  have both := back.seq (j := countTicks B) fun _ fr n =>
    count_run room wide ((fr 212 (by decide)).trans first) n (max_le ha hn) hd
  apply both.mono (by decide) le_rfl
  intro s _ hs
  simpa only [ratBits, ScalarBounds.bits_eq_size, max_assoc] using hs

#print axioms measure
#print axioms compare_run
#print axioms measure_run

end CVPRelease.VarianceRAM
