import ExactCVP.ReleaseWriterTrace

/-! # Preparing both copies of the unsigned magnitude -/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open Pilot.B

variable {w : Window} {z : ℤ} {q : ℕ} {m : Memory}

private theorem start_trace (room : ctl < w.hi) (top : q < w.hi)
    (word : bits z ≤ (w.env 0).width) (input : m 200 = z) (ptr : m 201 = (q : ℤ)) :
    ∃ u, Trace w scratch (block startOps) m u 7 ∧
      u 20 = 1 ∧ u 21 = 2 ∧ u 22 = 0 ∧ u 23 = z ∧ u 24 = -z ∧ u 25 = 1 ∧
      u 27 = ((q+1 : ℕ) : ℤ) ∧ u 201 = (q : ℤ) := by
  change 256 < w.hi at room
  have addr : addressBits q ≤ (w.env 0).width := address_word top.le
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨_, block_trace startOps ?_ ?_, ?_⟩
  · simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, input, ptr, word, addr, zero, word_one, word_two]
    omega
  · simp [startOps, writesIn, Named.Op.lower, Op.writeAddress, mem_scratch]
  · simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, input, ptr]

private theorem sign_trace (room : ctl < w.hi) (word : bits z ≤ (w.env 0).width)
    (zero : m 22 = 0) (pos : m 23 = z) (test : m 24 = -z) (init : m 25 = 1) :
    ∃ u, Trace w scratch (.ifPos r[24] (block negativeOps) .skip) m u 3 ∧
      u 23 = (z.natAbs : ℤ) ∧ u 25 = tag (decide (z < 0)) ∧
      ∀ i : ℕ, i ≠ 23 → i ≠ 25 → i ≠ 256 → u i = m i := by
  have wide : bits (m 24) ≤ (w.env 0).width := by rw [test, word_neg]; exact word
  by_cases neg : z < 0
  · have on : 0 < m 24 := by omega
    have safe : safeBlock w negativeOps m := by
      have small : bits (m 22) ≤ (w.env 0).width := by rw [zero]; exact Nat.zero_le _
      change 256 < w.hi at room
      simp [negativeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
        operands, wide, small, word_two]
      omega
    have dest : writesIn scratch negativeOps m := by
      simp [negativeOps, writesIn, Named.Op.lower, Op.writeAddress, mem_scratch]
    have run := (block_trace _ safe dest).ifPos (r := r[24]) (b := .skip) on room wide
    refine ⟨_, run, ?_, ?_, ?_⟩
    · simp [negativeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, test, zero, abs_of_neg neg]
    · simp [negativeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, tag, neg]
    · intro i h23 h25 _
      simp [negativeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h23, h25]
  · have off : ¬0 < m 24 := by omega
    have run := (Build.Trace.skip w scratch m).ifNonpos (r := r[24]) (a := block negativeOps)
      off room wide ctl_in_scratch
    refine ⟨_, run, ?_, ?_, ?_⟩
    · change (m.update 256 1) 23 = _
      simp [Finsupp.update_apply, pos, abs_of_nonneg (le_of_not_gt neg)]
    · change (m.update 256 1) 25 = _
      simp [Finsupp.update_apply, init, tag, neg]
    · intro i _ _ hi
      change (m.update 256 1) i = _
      simp [Finsupp.update_apply, hi]

/-- No initial values for the temporary registers are needed. On return,
23 and 24 hold the same magnitude and 25 holds the canonical sign tag. -/
theorem prepare_trace (room : ctl < w.hi) (top : q < w.hi)
    (word : bits z ≤ (w.env 0).width) (input : m 200 = z) (ptr : m 201 = (q : ℤ)) :
    ∃ u, Trace w scratch prepare m u 11 ∧
      u 20 = 1 ∧ u 21 = 2 ∧ u 23 = (z.natAbs : ℤ) ∧ u 24 = (z.natAbs : ℤ) ∧
      u 25 = tag (decide (z < 0)) ∧ u 27 = ((q+1 : ℕ) : ℤ) ∧ u 201 = (q : ℤ) := by
  obtain ⟨u, start, one, two, zero, pos, test, init, next, cur⟩ :=
    start_trace room top word input ptr
  obtain ⟨v, sign, mag, flag, keep⟩ := sign_trace room word zero pos test init
  have vz : v 22 = 0 := (keep 22 (by decide) (by decide) (by decide)).trans zero
  have copy : Trace w scratch (.atom (.add r[24] r[23] r[22])) v
      (v.update 24 (z.natAbs : ℤ)) 1 := by
    have safe : safeOp w v ((Named.Op.add r[24] r[23] r[22]).lower bank 0) := by
      change 256 < w.hi at room
      have small : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
      have wide : bits (v 23) ≤ (w.env 0).width := by rw [mag, word_abs]; exact word
      simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, vz, wide, small]
      omega
    have h := Build.Trace.atom (E := scratch) _ (by simp [Named.Op.lower]) safe
      (by simp [Named.Op.lower, Op.writeAddress, mem_scratch])
    simpa [Named.Op.lower, Op.eval, mag, vz] using h
  refine ⟨_, start.seq (sign.seq copy), ?_⟩
  simp [Finsupp.update_apply, mag, flag, keep, one, two, next, cur]

end CVPRelease.Writer
