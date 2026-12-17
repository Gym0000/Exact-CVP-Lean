import ExactCVP.ReleaseWarmTargetsFold

/-!
# Two actual reductions per row

Both normalization calls use the charged scalar code. The second target is
parked in 210 and 211 until the first target has also been reduced.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

variable {W : Window} {s : Mem} {n b a p c : ℕ} {x y : ℤ} {q r : ℚ}

theorem normalize_trace (room : 256 < W.hi) (one : 1 ≤ b) (wide : b ≤ (W.env 0).width)
    (num : s 20 = x) (den : s 21 = y) (wx : wordBits x ≤ b) (wy : wordBits y ≤ b)
    (val : (x : ℚ) / (y : ℚ) = q) :
    ∃ z j, Trace W temps Scalar.normCore s z j ∧ j ≤ 22+12*b ∧ PairAt z 20 q ∧ Fits b q := by
  obtain ⟨z, j, path, cost, hn, hd, wn, wd⟩ :=
    Scalar.normCore_run x y b num den room wx wy one wide
  rw [val] at hn hd
  rw [hn] at wn
  rw [hd] at wd
  exact ⟨z, j, ⟨path.steps, path.frame, path.prefixIn⟩, cost, ⟨hn, hd⟩, wn, wd⟩

theorem second_trace (room : 256 < W.hi) (wide : width n b ≤ W.width)
    (h : Acc b n q (s 20) (s 21)) :
    ∃ z j, Trace W temps second s z j ∧ j ≤ secondTicks n b ∧
      PairAt z 20 (-q / 2) ∧ Fits (halfBits n b) (-q / 2) := by
  obtain ⟨val, wx, wy⟩ := halve h
  have sz : halfBits n b ≤ (W.env 0).width :=
    le_trans (by unfold width; omega) (in_env wide)
  have wd : wordBits (s 21) ≤ (W.env 0).width := h.den.trans ((Nat.le_succ _).trans sz)
  have dbl : Trace W temps (block twiceOps) s (evalBlock twiceOps s) 1 := by
    refine Writer.block_trace twiceOps ?_ ?_
    · simp [twiceOps, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses, operands, wd]
      omega
    · simp [twiceOps, writesIn, Named.Op.lower, writtenAt]
  have hn : evalBlock twiceOps s 20 = s 20 := by
    simp [twiceOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply]
  have hd : evalBlock twiceOps s 21 = s 21 + s 21 := by
    simp [twiceOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply]
  obtain ⟨z, j, path, cost, out⟩ := normalize_trace room (Nat.succ_pos _) sz hn hd wx wy val
  exact ⟨z, _, dbl.seq path, Nat.add_le_add_left cost 1, out⟩

theorem save_trace (room : 256 < W.hi) (src : PairAt s 20 r) (wide : Fits (W.env 0).width r) :
    ∃ z, Trace W {25,210,211} (block saveOps) s z 4 ∧ PairAt z 210 r ∧ z 25 = 1 := by
  have den : s 21 = (r.den : ℤ) := src.den
  refine ⟨_, Writer.block_trace saveOps ?_ ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [saveOps, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses, operands,
      evalOp, Finsupp.update_apply, src.num, den, wide.1, wide.addr, one_width]
    omega
  · simp [saveOps, writesIn, Named.Op.lower, writtenAt]
  · simp [saveOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, src.num]
  · simp [saveOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, den]
  · simp [saveOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply]

/-- The two cross-products add at most one carry bit. -/
theorem sum_trace (room : 256 < W.hi) (wide : width n b ≤ W.width)
    (t : PairAt s 22 q) (u : PairAt s 20 r) (qt : Fits b q) (ru : Fits (halfBits n b) r) :
    ∃ z, Trace W temps (block sumOps) s z 4 ∧
      wordBits (z 20) ≤ width n b ∧ wordBits (z 21) ≤ width n b ∧
      (z 20 : ℚ) / (z 21 : ℚ) = q+r := by
  have d1 : s 23 = (q.den : ℤ) := t.den
  have d2 : s 21 = (r.den : ℤ) := u.den
  have l := (bits_mul_bound q.num (r.den : ℤ)).trans (Nat.add_le_add qt.1 ru.2)
  have h := (bits_mul_bound r.num (q.den : ℤ)).trans (Nat.add_le_add ru.1 qt.2)
  have den := (bits_mul_bound (r.den : ℤ) (q.den : ℤ)).trans (Nat.add_le_add ru.2 qt.2)
  rw [Nat.add_comm b] at l
  have wl := in_env wide
  unfold width at wl
  have qn := qt.1
  have rn := ru.1
  have qd := qt.addr
  have rd := ru.addr
  have path : Trace W temps (block sumOps) s (evalBlock sumOps s) 4 := by
    refine Writer.block_trace sumOps ?_ ?_
    · simp [sumOps, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses, operands,
        evalOp, Finsupp.update_apply, t.num, u.num, d1, d2]
      omega
    · simp [sumOps, writesIn, Named.Op.lower, writtenAt]
  refine ⟨_, path, ?_⟩
  have hn : evalBlock sumOps s 20 = q.num*r.den + r.num*q.den := by
    simp [sumOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, t.num, u.num, d1, d2]
  have hd : evalBlock sumOps s 21 = (r.den : ℤ)*q.den := by
    simp [sumOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, d1, d2]
  rw [hn, hd]
  exact ⟨bits_add_bound _ _ l h, Nat.le_succ_of_le den, combine q r⟩

/-- The result of the second normalization is in 20–21. The first one remains in 210–211. -/
structure Ready (q r : ℚ) (n b : ℕ) (s : Mem) : Prop where
  left : PairAt s 20 q
  right : PairAt s 210 r
  leftBits : Fits (width n b) q
  rightBits : Fits (halfBits n b) r

theorem first_trace (lo : 257 < c) (hi : c+2 ≤ W.hi) (wide : width n b ≤ W.width)
    (ptr : s 203 = (c : ℤ)) (src : PairAt s c q) (arg : PairAt s 20 r)
    (qt : Fits b q) (ru : Fits (halfBits n b) r) :
    ∃ z j, Trace W computing first s z j ∧ j ≤ firstTicks n b ∧
      z 202 = s 202 ∧ z 203 = ((c+2 : ℕ) : ℤ) ∧ Ready (q+r) r n b z := by
  have room : 256 < W.hi := by omega
  have sz : halfBits n b ≤ (W.env 0).width := le_trans (by unfold width; omega) (in_env wide)
  obtain ⟨u, save, parked, one⟩ := save_trace room arg (fits_mono ru sz)
  have src' : PairAt u c q := src.keep fun i h _ =>
    save.frame i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨v, load, hn, hd, advance⟩ := fetch_trace r[203] (by decide) lo hi
    ((save.frame 203 (by simp)).trans ptr) one src' (fits_mono qt (input_env wide))
  have fr : SameOutside {22,23,203} u v := load.frame
  have arg' : PairAt v 20 r :=
    ⟨(fr 20 (by simp)).trans ((save.frame 20 (by simp)).trans arg.num),
     (fr 21 (by simp)).trans ((save.frame 21 (by simp)).trans arg.den)⟩
  obtain ⟨a, sum, wx, wy, val⟩ := sum_trace room wide ⟨hn, hd⟩ arg' qt ru
  obtain ⟨z, j, norm, cost, result, bound⟩ :=
    normalize_trace room (Nat.succ_pos _) (in_env wide) rfl rfl wx wy val
  have tail := sum.seq norm
  have sub : temps ⊆ computing := Finset.Subset.trans
    (show temps ⊆ folding from Finset.subset_union_left) Finset.subset_union_left
  have path : Trace W computing first s z (4+(4+(4+j))) :=
    (save.mono (by simp [Finset.insert_subset_iff, mem_computing, mem_folding])).seq
      ((load.mono (by simp [Finset.insert_subset_iff, mem_computing, mem_folding])).seq
        (tail.mono sub))
  refine ⟨z, _, path, by unfold firstTicks width; omega, ?_,
    (tail.frame 203 (by simp)).trans advance, result, ?_, bound, ru⟩
  · exact (tail.frame _ (by simp)).trans ((fr _ (by simp)).trans (save.frame _ (by simp)))
  · exact ⟨(tail.frame 210 (by simp)).trans ((fr _ (by simp)).trans parked.num),
      (tail.frame 211 (by simp)).trans ((fr _ (by simp)).trans parked.den)⟩

#print axioms normalize_trace
#print axioms second_trace
#print axioms first_trace

end CVPRelease.WarmTargets
