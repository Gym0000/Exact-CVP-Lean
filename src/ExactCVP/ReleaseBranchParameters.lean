import ExactCVP.ReleaseBranchBounds

/-! # Charged parameter construction on the positive path -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

variable {W : Window} {m : Memory} {n : ℕ} {c : Schedule}

/-- Seed the length loop with exactly the natural predecessor of twice the rank. -/
theorem seed_run (room : 256 < W.hi) (wide : n.size + 1 ≤ (W.env 0).width)
    (hn : 0 < n) (rank : m 200 = (n : ℤ)) :
    Runs W (block seedOps) m 3 writes (fun u => u 20 = ((2*n-1 : ℕ) : ℤ)) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := (show 1 ≤ (W.env 0).width by omega)
  have dbl : bits ((n : ℤ) + n) ≤ (W.env 0).width :=
    (bits_add_bound _ _ (L := n.size) le_rfl le_rfl).trans wide
  refine Runs.block seedOps ?_ ?_ ?_
  · simp [seedOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, rank, one, dbl, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [seedOps, writesIn, Named.Op.lower, Op.writeAddress, writes]
  · simp [seedOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rank]
    omega

/-- At the dividing instruction, the live divisor is strictly positive.
The natural subtraction is justified before casting to the machine integer. -/
theorem pad_run (room : 256 < W.hi) (wide : n.size + 1 ≤ (W.env 0).width)
    (hn : 0 < n) (rank : m 200 = (n : ℤ)) (len : m 21 = (logarithm n : ℤ)) :
    Runs W (block padOps) m 6 writes (fun u =>
      u 31 = (logarithm n : ℤ) ∧ u 32 = (pad n : ℤ)) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := (show 1 ≤ (W.env 0).width by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have sub : (n : ℤ) - 1 = ((n-1 : ℕ) : ℤ) := by omega
  have pre : bits ((n : ℤ) - 1) ≤ n.size := by
    rw [sub, Setup.bits_nat]
    exact Nat.size_le_size (Nat.sub_le ..)
  have quot : bits (((n : ℤ) - 1) / logarithm n) ≤ n.size := by
    rw [sub, ← Int.natCast_ediv, Setup.bits_nat]
    exact Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.sub_le ..))
  have hlog := (log_bits n).trans wide
  have divisor : 0 < m 21 := by rw [len, Int.natCast_pos]; exact log_pos hn
  refine Runs.block padOps ?_ ?_ ?_
  · simp [padOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, rank, len, zero, one,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [padOps, writesIn, Named.Op.lower, Op.writeAddress, writes]
  · simp [padOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rank, len,
      pad, hn.ne', Nat.cast_sub hn]

theorem height_run (room : 256 < W.hi) (wide : 4*n.size + 9 ≤ (W.env 0).width)
    (len : m 31 = (logarithm n : ℤ)) (hp : m 32 = (pad n : ℤ)) :
    Runs W (block heightOps) m 4 writes (fun u =>
      u 31 = (logarithm n : ℤ) ∧ u 32 = (pad n : ℤ) ∧ u 33 = (height n : ℤ)) := by
  have lit : bits (24 : ℤ) ≤ (W.env 0).width :=
    (show bits (24 : ℤ) ≤ 5 by decide).trans (by omega)
  have hlog := log_bits n
  have sq := bits_mul_bound (logarithm n) (logarithm n)
  have fourth := bits_mul_bound ((logarithm n : ℤ) * logarithm n)
    ((logarithm n : ℤ) * logarithm n)
  rw [Setup.bits_nat] at sq
  refine Runs.block heightOps ?_ ?_ ?_
  · simp [heightOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, len, lit, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [heightOps, writesIn, Named.Op.lower, Op.writeAddress, writes]
  · simp [heightOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      len, hp, height_eq]

/-- All three rank reductions are floors. The last division gives the block size. -/
theorem division_run (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ))
    (len : m 31 = (logarithm n : ℤ)) (hp : m 32 = (pad n : ℤ))
    (hj : m 33 = (height n : ℤ)) :
    Runs W (block divisionOps) m 6 writes (Values c n) := by
  rw [width_eq] at wide
  have divisor : 0 < m 201 := by omega
  have big : bits (100000 : ℤ) ≤ (W.env 0).width :=
    (show bits (100000 : ℤ) ≤ 17 by decide).trans (by omega)
  have ten : bits (10 : ℤ) ≤ (W.env 0).width :=
    (show bits (10 : ℤ) ≤ 4 by decide).trans (by omega)
  have small : bits ((n : ℤ) / c.q) ≤ n.size := by
    rw [← Int.natCast_ediv, Setup.bits_nat]
    exact Nat.size_le_size (hot_le c n)
  have smaller : bits ((n : ℤ) / c.q / 100000) ≤ n.size := by
    exact_mod_cast (show bits ((labels c n : ℕ) : ℤ) ≤ n.size from
      Nat.size_le_size (labels_le c n))
  refine Runs.block divisionOps ?_ ?_ ?_
  · simp [divisionOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, rank, q, big, ten,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [divisionOps, writesIn, Named.Op.lower, Op.writeAddress, writes]
  · constructor <;> simp [divisionOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, rank, q, len, hp, hj, hot, labels, cold, CVP.Parameters.block]

/-- Register 21 is initialized by the loop. It need not hold a counter on entry. -/
theorem parameters_run (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (hn : 0 < n) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    Runs W parametersText m (23 + 7 * logarithm n) writes (Values c n) := by
  have slack : n.size + 1 ≤ (W.env 0).width := by rw [width_eq] at wide; omega
  have seedBits : (2*n-1).size ≤ (W.env 0).width := by
    rw [← log_size]
    exact (log_le n).trans slack
  have large : 2 ≤ (W.env 0).width := by rw [width_eq] at wide; omega
  rw [show 23 + 7 * logarithm n =
    3 + ((1 + ((2*n-1).size * 7 + 3)) + (6 + (4 + 6))) by rw [log_size]; omega]
  apply (seed_run room slack hn rank).seq_same
  intro u fu hu
  have counted : Runs W Setup.sizeText u (1 + ((2*n-1).size * 7 + 3)) writes
      (fun v => v 21 = (logarithm n : ℤ)) := by
    apply (Setup.size_run room large seedBits hu).mono counter_subset le_rfl
    intro v _ hv
    rwa [log_size]
  apply counted.seq_same
  intro v fv hv
  have f := fu.trans fv
  have rv := (preserved f (i := 200) le_rfl (by decide)).trans rank
  apply (pad_run room slack hn rv hv).seq_same
  rintro a fa ⟨ha, hp⟩
  have hj : 4*n.size + 9 ≤ (W.env 0).width := by rw [width_eq] at wide; omega
  apply (height_run room hj ha hp).seq_same
  rintro b fb ⟨hl, hb, h⟩
  have frame := (f.trans fa).trans fb
  exact division_run room wide qmin
    ((preserved frame le_rfl (by decide)).trans rank)
    ((preserved frame (by decide) (by decide)).trans q) hl hb h

#print axioms parameters_run

end CVPRelease.Branch
