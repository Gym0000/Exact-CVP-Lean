import ExactCVP.ReleasePickLoopPrepare

/-! # Strict improvement and preservation of all five winning words -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem save_exact (l : Room W m n) (c : Control n i j u) (o : Output xs s n i u) :
    Exact W (block saveOps) u 5 selectWrites (Saved xs s n i) := by
  have hi : i ≤ Pick.count n := by have := c.total; omega
  apply Exact.of_block saveOps
  · have top := l.top
    have len := Nat.le_of_succ_le l.len
    have idx : addressBits i ≤ (W.env 0).width := l.counter hi
    have pow : addressBits (power n i) ≤ (W.env 0).width := l.pow _ hi
    have low := CenterRAM.addrWord
      ((Nat.le_of_lt_succ (Pick.lowerCut xs s n i).isLt).trans len)
    have high := CenterRAM.addrWord
      ((Nat.le_of_lt_succ (Pick.upperCut xs s n i).isLt).trans len)
    have gap := CenterRAM.addrWord ((gap_bound xs s n i).trans len)
    simp [saveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, c.index, c.zero, c.pow, o.lo, o.hi, o.gap]
    omega
  · simp [saveOps, writesIn, Named.Op.lower, writeAddress, selectWrites]
  · constructor <;> simp [saveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.index, c.zero, c.pow, o.lo, o.hi, o.gap]

theorem Best.keep (b : Best xs s n i u)
    (keep : ¬Pick.gap xs s n (i+1) < bestGap xs s n i) : Best xs s n (i+1) u := by
  have pos : 0 < i := by
    by_contra! h
    obtain rfl : i = 0 := by omega
    exact keep (Nat.lt_succ_of_le (gap_bound ..))
  have same : winner xs s n (i+1) = winner xs s n i :=
    (winner_succ ..).trans (ite_eq_right keep)
  have h := b.saved pos
  refine ⟨?_, fun _ => same.symm ▸ h⟩
  rw [bestGap, ite_eq_right (Nat.succ_ne_zero i), same]
  exact h.gap

theorem save_best (h : Saved xs s n (i+1) u)
    (better : Pick.gap xs s n (i+1) < bestGap xs s n i) : Best xs s n (i+1) u := by
  have same : winner xs s n (i+1) = i+1 := (winner_succ ..).trans (ite_eq_left better)
  refine ⟨?_, fun _ => ?_⟩
  · rw [bestGap, ite_eq_right (Nat.succ_ne_zero i), same]
    exact h.gap
  · rw [same]
    exact h

/-- One subtraction, one conditional jump, and either five copies or
a two-instruction transfer. The parameter i counts earlier visits. -/
def selectSteps (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :=
  1 + if Pick.gap xs s n (i+1) < bestGap xs s n i then 6 else 3

theorem select_exact (l : Room W m n) (c : Control n (i+1) j u)
    (o : Output xs s n (i+1) u) (b : Best xs s n i u) :
    Exact W select u (selectSteps xs s n i) selectWrites (Best xs s n (i+1)) := by
  have old := (best_bound xs s n i).trans l.len
  have fresh := (gap_bound xs s n (i+1)).trans (Nat.le_of_succ_le l.len)
  have wa : bits (u 53) ≤ (W.env 0).width := by rw [b.gap]; exact address_word old
  have wb : bits (u 34) ≤ (W.env 0).width := by rw [o.gap]; exact address_word fresh
  let v := u.update 49 (u 53 - u 34)
  have sub : Build.Trace W selectWrites (.atom (.sub r[49] r[53] r[34])) u v 1 :=
    Build.sub_run r[49] r[53] r[34] l.top (by decide) wa wb
  have eq : v 49 = (bestGap xs s n i : ℤ) - Pick.gap xs s n (i+1) := by
    simp [v, b.gap, o.gap]
  have wd : bits (v 49) ≤ (W.env 0).width :=
    (Nat.size_le_size (show (v 49).natAbs ≤ W.hi by omega)).trans
      (CenterRAM.addrWord le_rfl)
  have f : SameOutside {49} u v := SameOutside.update_singleton u 49 _
  unfold selectSteps
  split
  · rename_i better
    have cv : Control n (i+1) j v := c.frame fun r hr => f _ (by simp; omega)
    have ov : Output xs s n (i+1) v := ⟨(f _ (by decide)).trans o.lo,
      (f _ (by decide)).trans o.hi, (f _ (by decide)).trans o.gap⟩
    obtain ⟨z, path, saved, fr, pre⟩ := save_exact l cv ov
    have save : Build.Trace W selectWrites (block saveOps) v z 5 := ⟨path, fr, pre⟩
    have tr := sub.seq (save.ifPos (r := r[49]) (b := .skip)
      (show 0 < v 49 by omega) l.top wd)
    exact ⟨z, tr.steps, save_best saved better, tr.frame, tr.writes⟩
  · rename_i keep
    have tr := sub.seq ((Build.Trace.skip W selectWrites v).ifNonpos (r := r[49])
      (a := block saveOps) (show ¬0 < v 49 by omega) l.top wd (by decide))
    refine ⟨_, tr.steps, (b.keep keep).frame ?_, tr.frame, tr.writes⟩
    intro r lo hi
    rw [Finsupp.update_apply, ite_eq_right (show r ≠ ctl by change r ≠ 256; omega)]
    exact f r (by simp; omega)

#print axioms select
#print axioms select_exact

end CVPRelease.PickLoop
