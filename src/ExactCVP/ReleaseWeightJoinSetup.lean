import ExactCVP.ReleaseWeightJoinPack

/-! # Installing the scoring descriptor from the read-only header -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

variable {W : Window} {s : Memory} {p N m h b : ℕ} {D : ℤ} {Q : ℚ}
  {X : Split.IntTable m h} {y : Fin m → ℤ} {Z : Split.IntTable N h}

/-- The retained pointer in 224 is separate from all three subroutines' scratch banks. -/
structure Start (p m h N : ℕ) (s : Memory) : Prop where
  args : ScoreRAM.TableArgs p (targetBase p m h) (rowBase p m h) (scoreBase p m h N) m h N s
  children : s 224 = (rowBase p m h : ℤ)

theorem setup_run (high : 258 ≤ p) (top : limit (scoreBase p m h N) N ≤ W.hi)
    (pos : 0 < N) (hd : Header p m h N D Q b s) :
    Runs W setup s 11 setupWrites (Start p m h N) := by
  rw [limit_eq] at top
  have stride : h ≤ N*h := by simpa using Nat.mul_le_mul_right h pos
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have wh : addressBits h ≤ (W.env 0).width := address_word (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits N ≤ (W.env 0).width := address_word (by omega)
  have wx : bits ((m : ℤ)*h) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := m*h) (by omega)
  have wz : bits ((N : ℤ)*h) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := N*h) (by omega)
  have wq : bits ((p : ℤ)+m*h) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := p+m*h) (by omega)
  have wr : bits ((p : ℤ)+m*h+m) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := p+m*h+m) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply,
      hd.rows, hd.stride, hd.base, hd.count, wm, wh, wp, wn, wx, wz, wq, wr]
    omega
  · simp [writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_setupWrites]
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    all_goals
      simp [evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
        hd.rows, hd.stride, hd.base, hd.count, scoreBase, rowBase, targetBase]

theorem start_run (high : 258 ≤ p) (top : limit (scoreBase p m h N) N ≤ W.hi)
    (pos : 0 < N) (entry : Entry p X y Z D Q b s) :
    Runs W setup s 11 setupWrites (fun u =>
      ScoreRAM.TableInput p (targetBase p m h) (rowBase p m h) (scoreBase p m h N) X y Z u ∧
      u 224 = (rowBase p m h : ℤ)) := by
  apply (setup_run high top pos entry.header).result
  intro u fr regs
  have keep := entry.keep high (fr.mono (Finset.subset_union_left.trans (prepare_sub ..)))
  exact ⟨⟨regs.args, keep.matrix, keep.target, keep.children⟩, regs.children⟩

#print axioms setup_run
#print axioms start_run
end CVPRelease.WeightJoin
