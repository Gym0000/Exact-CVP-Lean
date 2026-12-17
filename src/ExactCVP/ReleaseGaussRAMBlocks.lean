import ExactCVP.ReleaseGaussRAMDouble

/-!
# Comparison, literal zero, precision and parameter setup

The cutoff path only writes the difference, the result and the branch
control word. In particular its frame protects all of 200 through 203.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open RSA.Machine.Primitives

def cutoffWrites : Finset ℕ := {20, 256}

theorem cutoff_subset : cutoffWrites ⊆ writes := by
  intro i hi
  simp only [cutoffWrites, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_writes]
  omega

variable {W : Window} {m : Memory} {h w : ℕ} {x y : ℤ}

theorem test_exact (room : ctl < W.hi) (wide : argWidth (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    ExpLoop.Exact W (block testOps) m 2 cutoffWrites (fun n => n 20 = (h : ℤ)*y - x) := by
  have small := (small_le _).trans wide
  have wh : addressBits h ≤ (W.env 0).width := (nat_bits h).trans (by omega)
  have wx := bx.trans (by omega : w ≤ (W.env 0).width)
  have wy := by'.trans (by omega : w ≤ (W.env 0).width)
  have wp := (AtanLoop.product_bits (nat_bits h) by').trans
    (by omega : h+w ≤ (W.env 0).width)
  change 256 < W.hi at room
  apply ExpLoop.Exact.of_block testOps
  · simp [testOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, a.precision, a.numerator, a.denominator,
      wh, wx, wy, wp]
    omega
  · simp [testOps, writesIn, Named.Op.lower, Op.writeAddress, cutoffWrites]
  · simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.precision, a.numerator, a.denominator]

theorem zero_exact (room : ctl < W.hi) :
    ExpLoop.Exact W zeroText m 1 cutoffWrites (fun n => n 20 = 0) := by
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  change 256 < W.hi at room
  apply ExpLoop.Exact.of_block [.const r[20] 0]
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, w0]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, cutoffWrites]
  · simp [evalBlock, Named.Op.lower, Op.eval]

/-- Compute the index in the exact input register of the Machin wrapper. -/
theorem precision_runs (room : ctl < W.hi) (wide : h+1 ≤ (W.env 0).width)
    (input : m 210 = (h : ℤ)) :
    Runs W (block precisionOps) m 3 writes (fun n => n 202 = (precision h : ℤ)) := by
  have wh : addressBits h ≤ (W.env 0).width := (nat_bits h).trans (by omega)
  have w6 : bits (6 : ℤ) ≤ (W.env 0).width := AtanLoop.literal_word room (n := 6) (by decide)
  have wd := (bits_add_bound _ _ (nat_bits h) (nat_bits h)).trans wide
  change 256 < W.hi at room
  apply Runs.block
  · simp [precisionOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, input, wh, w6, wd]
    omega
  · simp [precisionOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [precisionOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      input, precision, two_mul]

theorem setup_runs (room : ctl < W.hi) (wide : argWidth (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (bx : bits x ≤ w) (by' : bits y ≤ w)
    (pair : AtanLoop.PairAt m (piRatio (precision h))) :
    Runs W (block setupOps) m 7 writes (Prepared (scaledNum h x) (scaledDen h y) h) := by
  have small := (small_le _).trans wide
  have wh : addressBits h ≤ (W.env 0).width := (nat_bits h).trans (by omega)
  have wc : bits ((h : ℤ)+1) ≤ (W.env 0).width := by
    simpa using (nat_bits (h+1)).trans (by omega : h+1 ≤ (W.env 0).width)
  have wx := bx.trans (by omega : w ≤ (W.env 0).width)
  have wy := by'.trans (by omega : w ≤ (W.env 0).width)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := AtanLoop.literal_word room (n := 1) (by decide)
  have w10 : bits (10 : ℤ) ≤ (W.env 0).width := AtanLoop.literal_word room (n := 10) (by decide)
  obtain ⟨wp, wq⟩ := pair_bits w h
  change 256 < W.hi at room
  apply Runs.block
  · simp [setupOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, a.precision, a.numerator, a.denominator,
      pair.1, pair.2, wh, wx, wy, wc, w1, w10, wp.trans wide, wq.trans wide]
    omega
  · simp [setupOps, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
    all_goals simp [setupOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.precision, a.numerator, a.denominator, pair.1, pair.2, scaledNum, scaledDen, terms]

/-- The physical bridge from cells 20 and 21 to the exponential ABI. -/
theorem prepare_runs (room : ctl < W.hi) (wide : argWidth (w+h) ≤ (W.env 0).width)
    (a : Inputs m h x y) (bx : bits x ≤ w) (by' : bits y ≤ w)
    (pair : AtanLoop.PairAt m (piRatio (precision h))) :
    Runs W prepareText m (7 + doubleTicks h) writes
      (fun n => ExpLoop.Inputs n (scaledNum h x) (scaledDen h y) (terms h) h) := by
  have small := (small_le _).trans wide
  apply (setup_runs room wide a bx by' pair).seq_same
  exact fun _ _ start => double_runs room (by omega) start

end CVPRelease.GaussRAM
