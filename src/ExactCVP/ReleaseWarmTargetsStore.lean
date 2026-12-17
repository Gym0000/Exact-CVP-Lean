import ExactCVP.ReleaseWarmTargetsNormalize

/-! # Two pairs of indirect stores, including the cursor updates and row decrement -/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

variable {W : Window} {s : Mem} {u v k n b : ℕ} {q r : ℚ}

theorem putFirst_trace (lo : 257 < u) (hi : u+2 ≤ W.hi)
    (ptr : s 204 = (u : ℤ)) (arg : PairAt s 20 q) (wide : Fits (W.env 0).width q) :
    ∃ z, Trace W ({25,204} ∪ rg u 2) (block putFirst) s z 5 ∧
      PairAt z u q ∧ z 204 = ((u+2 : ℕ) : ℤ) ∧ z 25 = 1 := by
  have wu : addrBits u ≤ (W.env 0).width := address_word (by omega)
  have wu1 : wordBits ((u : ℤ)+1) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := u+1) (by omega)
  have inc : ((u : ℤ)+1).toNat = u+1 := by omega
  have den : s 21 = (q.den : ℤ) := arg.den
  have a : 204 ≠ u := by omega
  have c : 204 ≠ u+1 := by omega
  have d : 25 ≠ u := by omega
  have e : 25 ≠ u+1 := by omega
  have f : 21 ≠ u := by omega
  refine ⟨_, Writer.block_trace putFirst ?_ ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [putFirst, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses, operands,
      evalOp, Finsupp.update_apply, ptr, inc, arg.num, den, wide.1, wide.addr, wu, wu1,
      one_width, a, c, d, e, f]
    omega
  · simp [putFirst, writesIn, Named.Op.lower, writtenAt, evalOp, Finsupp.update_apply,
      ptr, a, d, inc]
  · simp [putFirst, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, arg.num,
      a, d, inc, Ne.symm a]
  · simp [putFirst, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, den,
      a, d, inc, Ne.symm c, f]
  · simp [putFirst, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr,
      a, c, d, e, inc]
    omega
  · simp [putFirst, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, a, d, e, inc]

theorem putSecond_trace (lo : 257 < v) (hi : v+2 ≤ W.hi) (hk : k+1 ≤ W.hi)
    (ptr : s 205 = (v : ℤ)) (arg : PairAt s 210 r) (wide : Fits (W.env 0).width r)
    (one : s 25 = 1) (count : s 207 = ((k+1 : ℕ) : ℤ)) :
    ∃ z, Trace W ({205,207} ∪ rg v 2) (block putSecond) s z 5 ∧
      PairAt z v r ∧ z 205 = ((v+2 : ℕ) : ℤ) ∧ z 207 = (k : ℤ) := by
  have wv : addrBits v ≤ (W.env 0).width := address_word (by omega)
  have wv1 : wordBits ((v : ℤ)+1) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := v+1) (by omega)
  have wk : wordBits (s 207) ≤ (W.env 0).width := by rw [count]; exact address_word hk
  have inc : ((v : ℤ)+1).toNat = v+1 := by omega
  have den : s 211 = (r.den : ℤ) := arg.den
  have a : 205 ≠ v := by omega
  have c : 205 ≠ v+1 := by omega
  have d : 25 ≠ v := by omega
  have e : 25 ≠ v+1 := by omega
  have f : 211 ≠ v := by omega
  have g : 207 ≠ v := by omega
  have h : 207 ≠ v+1 := by omega
  refine ⟨_, Writer.block_trace putSecond ?_ ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [putSecond, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses, operands,
      evalOp, Finsupp.update_apply, ptr, inc, arg.num, den, wide.1, wide.addr, wv, wv1,
      one_width, one, wk, a, c, d, e, f, g, h]
    omega
  · simp [putSecond, writesIn, Named.Op.lower, writtenAt, evalOp, Finsupp.update_apply,
      ptr, one, a, d, inc]
  · simp [putSecond, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, one, arg.num,
      a, d, inc, Ne.symm a, Ne.symm g]
  · simp [putSecond, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, one, den,
      a, d, inc, Ne.symm c, Ne.symm h, f]
  · simp [putSecond, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr,
      a, c, d, e, inc, one]
    omega
  · simp [putSecond, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ptr, one, count,
      a, d, e, inc, g, h]

theorem commit_trace (lu : 257 < u) (lv : 257 < v) (hu : u+2 ≤ W.hi) (hv : v+2 ≤ W.hi)
    (sep : apart u 2 v 2) (hk : k+1 ≤ W.hi) (wide : width n b ≤ W.width)
    (pu : s 204 = (u : ℤ)) (pv : s 205 = (v : ℤ)) (count : s 207 = ((k+1 : ℕ) : ℤ))
    (ready : Ready q r n b s) :
    ∃ z, Trace W (writes u v 1) commitRow s z 10 ∧ PairAt z u q ∧ PairAt z v r ∧
      z 202 = s 202 ∧ z 203 = s 203 ∧ z 204 = ((u+2 : ℕ) : ℤ) ∧
      z 205 = ((v+2 : ℕ) : ℤ) ∧ z 207 = (k : ℤ) := by
  obtain ⟨x, left, pair, adv, one⟩ :=
    putFirst_trace lu hu pu ready.left (fits_mono ready.leftBits (in_env wide))
  have keep (i : ℕ) (low : 200 ≤ i) (high : i < 256) (ne : i ≠ 204) : x i = s i :=
    left.frame i (by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
      omega)
  have saved := ready.right.keep (z := x) fun i lo hi => keep i (by omega) (by omega) (by omega)
  have wr : halfBits n b ≤ (W.env 0).width := le_trans (by unfold width; omega) (in_env wide)
  obtain ⟨z, right, pair', adv', dec⟩ := putSecond_trace lv hv hk
    ((keep _ (by decide) (by decide) (by decide)).trans pv) saved (fits_mono ready.rightBits wr)
    one ((keep _ (by decide) (by decide) (by decide)).trans count)
  have lower (i : ℕ) (low : 202 ≤ i) (high : i ≤ 204) : z i = x i :=
    right.frame i (by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
      omega)
  have path : Trace W (writes u v 1) commitRow s z 10 := by
    apply (left.mono ?_).seq (right.mono ?_)
    all_goals
      intro i hi
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg] at hi
      rw [mem_writes, mem_scratch, mem_computing, mem_folding]
      omega
  refine ⟨z, path, pair.keep ?_, pair', ?_, ?_, (lower _ (by decide) (by decide)).trans adv,
    adv', dec⟩
  · intro i lo hi
    apply right.frame
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    unfold apart at sep
    omega
  · exact (lower _ (by decide) (by decide)).trans (keep _ (by decide) (by decide) (by decide))
  · exact (lower _ (by decide) (by decide)).trans (keep _ (by decide) (by decide) (by decide))

#print axioms commit_trace

end CVPRelease.WarmTargets
