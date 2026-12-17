import ExactCVP.ReleaseHashBlockFacts

/-! # The thirteen instructions from the guard to the first address pair -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P base dst : ℕ} {W : Window} {m : Memory}

theorem word_between {z : ℤ} (lo : 0 ≤ z) (hi : z ≤ W.hi) :
    bits z ≤ (W.env 0).width := by
  rw [← Int.toNat_of_nonneg lo]
  exact address_word (by omega)

theorem split_exact (lay : Layout W N P base dst) (k : Fin (P*P))
    (one : m 20 = 1) (side : m 211 = (P : ℤ)) (count : m 30 = (k.val : ℤ) + 1) :
    ∃ u, ExactRun W (block splitOps) m u 3 (rg 30 3) ∧
      u 30 = (k.val : ℤ) ∧ u 31 = (k.divNat.val : ℤ) ∧ u 32 = (k.modNat.val : ℤ) := by
  have room := lay.room
  have hk := k.isLt.trans_le lay.square
  have wp : addressBits P ≤ (W.env 0).width := address_word lay.side
  have wk : addressBits k.val ≤ (W.env 0).width := address_word hk.le
  have wc : bits ((k.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hk
  have safe : safeBlock W splitOps m := by
    simp [splitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, count, one, side, wc, wk, wp, Writer.word_one]
    omega
  have wr : writesIn (rg 30 3) splitOps m := by
    simp [splitOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock splitOps safe wr, ?_⟩
  simp [splitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, count, one,
    side, Fin.divNat, Fin.modNat, Int.natCast_ediv, Int.natCast_emod]

theorem gate_exact (lay : Layout W N P base dst) (hN : 0 < N) (fit : N ≤ P)
    (i j : Fin P) (side : m 211 = (P : ℤ)) (cut : m 22 = (P : ℤ) + N - 1)
    (row : m 31 = (i.val : ℤ)) (col : m 32 = (j.val : ℤ)) :
    ∃ u, ExactRun W (block gateOps) m u 6 (rg 33 2) ∧
      u 33 = ((duplicate hN i).val : ℤ) ∧ u 34 = ((duplicate hN j).val : ℤ) := by
  have room := lay.room
  have cap := lay.cutoff fit
  have wp : addressBits P ≤ (W.env 0).width := address_word lay.side
  have wc : bits ((P : ℤ) + N - 1) ≤ (W.env 0).width := word_between (by omega) (by omega)
  have wi (a : Fin P) : addressBits a.val ≤ (W.env 0).width :=
    address_word (a.isLt.le.trans lay.side)
  have wd (a : Fin P) : bits ((P : ℤ) + N - 1 - a.val) ≤ (W.env 0).width :=
    word_between (by omega) (by omega)
  have wq (a : Fin P) : bits (((P : ℤ) + N - 1 - a.val) / P) ≤ (W.env 0).width :=
    (div_bits ..).trans (wd a)
  have safe : safeBlock W gateOps m := by
    simp [gateOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, side, cut, row, col, wp, wc, wi, wd, wq]
    omega
  have wr : writesIn (rg 33 2) gateOps m := by
    simp [gateOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock gateOps safe wr, ?_⟩
  simp [gateOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    side, cut, row, col, gate_value hN fit]

theorem offset_exact (lay : Layout W N P base dst) (i j : Fin N)
    (dim : m 210 = (N : ℤ)) (row : m 33 = (i.val : ℤ)) (col : m 34 = (j.val : ℤ)) :
    ∃ u, ExactRun W (block offsetOps) m u 4 (rg 35 2) ∧
      u 35 = ((i.val*N + j.val : ℕ) : ℤ) ∧ u 36 = ((j.val*N + i.val : ℕ) : ℤ) := by
  have room := lay.room
  have hn := (Nat.le_mul_self N).trans lay.inputSquare
  have wn : addressBits N ≤ (W.env 0).width := address_word hn
  have wi (a : Fin N) : addressBits a.val ≤ (W.env 0).width :=
    address_word (a.isLt.le.trans hn)
  have wt (a : Fin N) : bits ((a.val : ℤ) * N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word ((Nat.mul_le_mul_right N a.isLt.le).trans lay.inputSquare)
  have safe : safeBlock W offsetOps m := by
    simp [offsetOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, dim, row, col, wn, wi, wt]
    omega
  have wr : writesIn (rg 35 2) offsetOps m := by
    simp [offsetOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock offsetOps safe wr, ?_⟩
  simp [offsetOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dim, row, col]

/-- The two source offsets are distinct computations. Both use the true
stride N, even though the output index was split with the padded stride P. -/
structure Offsets (k : ℕ) (i j : Fin N) (m : Memory) : Prop where
  index : m 30 = (k : ℤ)
  forward : m 35 = ((i.val*N + j.val : ℕ) : ℤ)
  reverse : m 36 = ((j.val*N + i.val : ℕ) : ℤ)

theorem indices_exact (lay : Layout W N P base dst) (hN : 0 < N) (fit : N ≤ P)
    (k : Fin (P*P)) (dim : m 210 = (N : ℤ)) (side : m 211 = (P : ℤ))
    (one : m 20 = 1) (cut : m 22 = (P : ℤ) + N - 1) (count : m 30 = ((k.val+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun W indices m u 13 (rg 30 7) ∧
      Offsets k.val (duplicate hN k.divNat) (duplicate hN k.modNat) u := by
  obtain ⟨s, a, dec, row, col⟩ := split_exact lay k one side (by simpa using count)
  obtain ⟨t, b, i, j⟩ := gate_exact lay hN fit k.divNat k.modNat
    ((a.frame _ (by simp)).trans side) ((a.frame _ (by simp)).trans cut) row col
  obtain ⟨u, c, f, g⟩ := offset_exact lay _ _
    ((b.frame _ (by simp)).trans ((a.frame _ (by simp)).trans dim)) i j
  have ix := (c.frame 30 (by simp)).trans ((b.frame 30 (by simp)).trans dec)
  exact ⟨u, (a.enlarge (rg_subset (by decide) (by decide))).seq
    ((b.enlarge (rg_subset (by decide) (by decide))).seq
      (c.enlarge (rg_subset (by decide) (by decide)))), ix, f, g⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.gate_exact
#print axioms CVPRelease.HashBlock.indices_exact
