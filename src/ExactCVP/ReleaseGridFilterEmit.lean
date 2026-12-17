import ExactCVP.ReleaseGridFilterFetch

/-! # Two consecutive stores at the current frontier -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

theorem emit_exact (l : Room W a C p b k d (q :: qs))
    (c : Cursor (p+2) qs.length b k d u)
    (num : u 212 = (q.1 : ℤ)) (den : u 213 = (q.2 : ℤ)) :
    Exact W (block emitOps) u 7 (changes b 1) (fun v =>
      Cursor (p+2) qs.length (b+2) (k+1) d v ∧ PairAt v b q) := by
  have high := l.lay.high
  have cap := l.capacity
  rw [List.length_cons] at cap
  have cnt := l.count
  have wb := CenterRAM.addrWord (W := W) (show b ≤ W.hi by omega)
  have wk := CenterRAM.addrWord (W := W) (show k ≤ W.hi by omega)
  have wp : bits ((b:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wo : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  obtain ⟨wn,wd⟩ := l.data
  have eff : ((b:ℤ)+1).toNat = b+1 := by omega
  have ne (i : ℕ) (h : i ≤ 256) : i ≠ b := by omega
  have ne' (i : ℕ) (h : i ≤ 256) : i ≠ b+1 := by omega
  have safe : safeBlock W emitOps u := by
    simp (disch := decide) [emitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, c.dest, c.count, c.one, c.zero, num, den, eff, ne, ne']
    omega
  have wr : writesIn {114,115,212,213,b,b+1} emitOps u := by
    simp [emitOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      c.dest, c.one, eff, ne 114 (by decide), ne 116 (by decide)]
  have sub : ({114,115,212,213,b,b+1} : Finset ℕ) ⊆ changes b 1 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_changes, mem_scratch]
    by_cases h : 112 ≤ i ∧ i ≤ 118 ∨ 211 ≤ i ∧ i ≤ 213
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by omega)
  have f := evalBlock_frame wr
  refine ⟨_, Steps.block emitOps safe, ?_, f.mono sub,
    prefixIn_mono (prefixIn_block emitOps safe wr) sub⟩
  refine ⟨⟨(f _ (by simp; omega)).trans c.ptr, (f _ (by simp; omega)).trans c.left, ?_, ?_,
    (f _ (by simp; omega)).trans c.one, (f _ (by simp; omega)).trans c.threshold,
    (f _ (by simp; omega)).trans c.zero⟩, ?_, ?_⟩
  all_goals
    simp (disch := decide) [emitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.dest, c.count, c.one, c.zero, num, den, eff, ne, ne']
  all_goals omega

#print axioms emit_exact

end CVPRelease.GridFilter
