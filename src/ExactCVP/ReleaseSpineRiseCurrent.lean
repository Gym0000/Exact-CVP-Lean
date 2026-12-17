import ExactCVP.ReleaseSpineRiseScale

/-! # The unconditional pop and current rank calculation -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}

structure Cursor (d n j : ℕ) (u : Memory) : Prop where
  rank : u 205 = (n : ℤ)
  ptr : u 217 = (top d j : ℤ)
  count : u 218 = (j : ℤ)

structure Primed (d n j : ℕ) (u : Memory) : Prop extends Cursor d n j u where
  one : u 23 = 1
  six : u 24 = 6
  zero : u 25 = 0

/-- A literal copy of the actual row followed by the incoming suffix rank. -/
structure Loaded (d j : ℕ) (f : Frame n) (p : Fraction) (v : Memory) : Prop
    extends Cursor d n j v where
  start : v 170 = (f.start : ℤ)
  num : v 171 = p.num
  den : v 172 = p.den
  index : v 173 = (f.result.index : ℤ)
  cut : v 174 = (f.cut : ℤ)
  flag : v 175 = if f.result.variance.isSome then 0 else 1
  cols : v 176 = (f.cols : ℤ)

theorem keep_words {xs : List ℤ} (high : 257 ≤ d)
    (row : WordsAt u d xs) (fr : SameOutside writes u v) : WordsAt v d xs := by
  intro i
  exact (preserved fr _ (.inl (by omega))).trans (row i)

theorem keep_rows (high : 257 ≤ d) (rows : Stored u d p fs)
    (fr : SameOutside writes u v) : Stored v d p fs :=
  fun i hi => keep_words (high.trans (Nat.le_add_right ..)) (rows i hi) fr

theorem record_width (h : Room W n b) (bounded : f.start ≤ n)
    (idx : f.result.index ≤ Pick.count n) (fit : Fits b p) :
    ∀ z ∈ record f p, bits z ≤ (W.env 0).width := by
  have cut := f.cut_le.trans (Nat.sub_le n f.start)
  simp only [record, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact h.rank (by omega)
  · exact (h.pair fit).1
  · exact (h.pair fit).2
  · exact h.index idx
  · exact h.rank (by omega)
  · split
    · exact Nat.zero_le _
    · exact WarmTargets.one_width W

theorem pop_path (h : Room W n b) (limit : top d (j+1) ≤ W.hi)
    (cur : Cursor d n (j+1) u) :
    Exec W lo hi writes (block popOps) u 6
      (fun v => Primed d n j v ∧ v 26 = (top d j : ℤ)) := by
  have reg := h.reg
  have w6 : bits 6 ≤ (W.env 0).width := address_word (i := 6) (by omega)
  have w1 := WarmTargets.one_width W
  have wp : addressBits (top d (j+1)) ≤ (W.env 0).width := address_word limit
  have wc : addressBits (j+1) ≤ (W.env 0).width :=
    address_word (by unfold top at limit; omega)
  have add : bits ((j : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]; exact wc
  have sub : (top d (j+1) : ℤ) - 6 = (top d j : ℤ) := by rw [SpineRAM.top_succ]; omega
  have prev : addressBits (top d j) ≤ (W.env 0).width :=
    address_word (i := top d j) (by rw [SpineRAM.top_succ] at limit; omega)
  refine Exec.block popOps ?_ ?_ rfl rfl ?_
  · simp [popOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, cur.ptr, cur.count, w6, w1, wp, add, sub, prev]
    omega
  · simp [popOps, writesIn, Named.Op.lower, opWrite, mem_writes]
  · refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩ <;>
      simp [popOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
        cur.rank, cur.ptr, cur.count, sub]

theorem current_path (h : Room W n b) (high : 257 ≤ d)
    (limit : top d (j+1) ≤ W.hi) (cur : Cursor d n (j+1) u)
    (row : WordsAt u (top d j) (record f p)) (bounded : f.start ≤ n)
    (idx : f.result.index ≤ Pick.count n) (fit : Fits b p) :
    Exec W (top d j) (top d (j+1)) writes current u 25
      (fun v => Loaded d j f p v ∧ Primed d n j v) := by
  have low : 257 ≤ top d j := high.trans (Nat.le_add_right ..)
  obtain ⟨a, pop, ready, ptr⟩ := pop_path (lo := top d j) (hi := top d (j+1)) h limit cur
  have words := keep_words low row pop.frame
  obtain ⟨x, load, eq⟩ := fetch_current (SpineRAM.record_length ..) words
    (record_width h bounded idx fit) low le_rfl (SpineRAM.top_succ d j).symm.le limit ptr
    ready.one ready.zero
  simp only [record, List.cons.injEq, and_true] at eq
  obtain ⟨start,num,den,index,cut,flag⟩ := eq
  have keep (r : ℕ) (hr : r < 26 ∨ 176 ≤ r) : x r = a r :=
    load.frame _ (by simp only [mem_fetch, currentRegs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil]; simp; omega)
  have rank := (keep 205 (by decide)).trans ready.rank
  have sub := Build.sub_run (E := writes) (m := x) r[176] r[205] r[170] h.reg
    (by decide) (by change bits (x 205) ≤ _; rw [rank]; exact h.rank (by omega))
    (by change bits (x 170) ≤ _; rw [start]; exact h.rank (by omega))
  have incl : fetchWrites currentRegs ⊆ writes := by decide
  have path := pop.seq ((load.mono incl).seq (Path.direct sub rfl rfl))
  let y := x.update 176 (x 205 - x 170)
  have same (i : ℕ) (hi : i ≠ 176) : y i = x i := by simp [y,Finsupp.update_apply,hi]
  have now : Cursor d n j y :=
    ⟨(same _ (by decide)).trans rank,
     (same _ (by decide)).trans ((keep _ (by decide)).trans ready.ptr),
     (same _ (by decide)).trans ((keep _ (by decide)).trans ready.count)⟩
  refine ⟨y, path, ⟨now,(same _ (by decide)).trans start, (same _ (by decide)).trans num,
    (same _ (by decide)).trans den, (same _ (by decide)).trans index,
    (same _ (by decide)).trans cut, (same _ (by decide)).trans flag, ?_⟩,
    now, (same _ (by decide)).trans ((keep _ (by decide)).trans ready.one),
    (same _ (by decide)).trans ((keep _ (by decide)).trans ready.six),
    (same _ (by decide)).trans ((keep _ (by decide)).trans ready.zero)⟩
  simp [y,rank,start,Frame.cols,Nat.cast_sub bounded]

#print axioms pop_path
#print axioms current_path
end CVPRelease.SpineRise
