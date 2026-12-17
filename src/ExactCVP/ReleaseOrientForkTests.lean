import ExactCVP.ReleaseOrientForkFixture

/-! # Relocated tests for equality, strict excess, emptiness and zero stride -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

namespace Test

open ScoreFold.Test (vec basis target)

theorem tie_output {s : Memory} (res : Searched (sample xs ys) s) :
    s 215 = 2 ∧ s 262 = -5 ∧ s 263 = 1 ∧ s 264 = 9 ∧ s 265 = 9 ∧
    s 33 = 0 ∧ s 220 = 9 ∧ s 217 = 266 ∧ s 225 = 267 ∧ s 266 = -5 := by
  have sol : SparsePairs.Result (sample xs ys).bases basis target xs ys
      (ActualTags.bitLift fun _ => true) s := res.result
  have sums := sol.integer.scan.sums
  have keys := sol.integer.scan.scores
  obtain ⟨i, best, index, key, _, copy⟩ := sol.integer.scan.winner (by decide)
  rw [scores] at keys best key
  rw [table] at sums copy
  have first : i = ⟨0, by decide⟩ := by
    apply Fin.ext
    apply SparsePairs.constant_first (by decide) best
    intro j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl
  subst i
  let : NeZero (xs.length*ys.length) := ⟨by decide⟩
  exact ⟨sol.integer.count, sums 0 0, sums 1 0, keys 0, keys 1, index, key,
    res.ptrs.answer, res.ptrs.tail, copy 0⟩

/-- Nonzero PC, a skipped random arm, an inclusive threshold, negative
coordinates, two distinct tied minima and an arbitrarily dirty workspace. -/
theorem placed_tie (s : Memory) :
    let a := start (entry xs ys s)
    ∃ z y, run (host coin) 29 a = PMF.pure z ∧
      z.pc = 159 ∧ z.mem 210 = 1 ∧ z.mem 211 = 2 ∧ z.mem 27 = 0 ∧
      run (host coin) 228 a = PMF.pure y ∧ y.pc = 305 ∧ y.halted = false ∧
      y.mem 215 = 2 ∧ y.mem 262 = -5 ∧ y.mem 263 = 1 ∧ y.mem 264 = 9 ∧ y.mem 265 = 9 ∧
      y.mem 33 = 0 ∧ y.mem 220 = 9 ∧ y.mem 217 = 266 ∧ y.mem 225 = 267 ∧ y.mem 266 = -5 ∧
      y.mem 19 = s 19 ∧ y.mem 140 = s 140 ∧ y.mem 199 = s 199 ∧ y.mem 257 = s 257 ∧
      (∀ j ≥ 267, y.mem j = s j) ∧
      (Guest.Clean 267 s → ∀ cap Z T, Call (sample xs ys) coin 3 305 cap Z T
        (host coin) a (PMF.pure ⟨(sample xs ys).choice, y, 228⟩)) := by
  intro a
  have raw : Raw (sample xs ys) a.mem := input s (.inl rfl) (.inl rfl)
  have small : (sample xs ys).Small := by decide
  obtain ⟨z, gate⟩ := route (s := a) (L := 305) raw 3 rfl (here coin) le_rfl
  obtain ⟨pc, bit, _⟩ := gate.sparse_entry small
  obtain ⟨y, ret⟩ := sparse_placed (s := a) (L := 305) raw fit small rfl (here coin) le_rfl
  obtain ⟨cnt, x, y', k₁, k₂, i, v, ptr, next, ans⟩ := tie_output ret.result
  have diff : z.mem 27 = 0 := gate.tested.decision.2.2.2
  have after := after_stop raw.layout ret.paid.frame
  have same (j : ℕ) (out : j ∉ writes (sample xs ys)) (away : j < 120 ∨ 131 < j)
      (lo : j < 258) : y.mem j = s j := by
    apply (ret.paid.frame j out).trans
    change entry xs ys s j = s j
    rw [entry, outside _ _ _ away]
    simp [data, Finsupp.update_apply, show j ≠ 258 by omega, show j ≠ 259 by omega,
      show j ≠ 260 by omega, show j ≠ 261 by omega]
  refine ⟨z, y, gate.paid.span.run, pc, bit, gate.tested.decision.2.1, diff,
    ret.paid.span.run, ret.pc, ret.paid.live, cnt, x, y', k₁, k₂, i, v, ptr, next, ans,
    same 19 ?_ (by decide) (by decide), same 140 ?_ (by decide) (by decide),
    same 199 ?_ (by decide) (by decide), same 257 ?_ (by decide) (by decide),
    fun j hj => (after j hj).trans (tail s xs ys j (by omega)), ?_⟩
  · rw [mem_writes, mem_low]; decide
  · rw [mem_writes, mem_low]; decide
  · rw [mem_writes, mem_low]; decide
  · rw [mem_writes, mem_low]; decide
  · intro clean cap Z T
    exact ret.call (fun j hj => (tail s xs ys j (by change 267 ≤ j at hj; omega)).trans
      (clean j hj)) cap Z T

theorem placed_empty (s : Memory) (l r : List (Coeff 1))
    (cases : (l = [] ∧ r = ys) ∨ (l = xs ∧ r = []) ∨ (l = [] ∧ r = [])) :
    ∃ y, run (host coin) 76 (start (entry l r s)) = PMF.pure y ∧
      y.pc = 305 ∧ y.mem 217 = 262 ∧ y.mem 225 = 263 ∧ y.mem 262 = 0 ∧
      y.mem 215 = 0 ∧ y.mem 33 = 0 ∧ y.mem 220 = 0 ∧ y.mem 263 = s 263 := by
  have raw := input (l := l) (r := r) s
    (cases.elim (fun h => .inr h.1) (fun h => h.imp And.left And.left))
    (cases.imp And.right (fun h => h.elim And.right And.right))
  have empty : (sample l r).u = 0 ∨ (sample l r).v = 0 := by
    rcases cases with ⟨rfl,_⟩ | ⟨_,rfl⟩ | ⟨rfl,_⟩ <;> simp [sample]
  obtain ⟨y, ret, path, ptr, top, row, zero, idx, score, _⟩ :=
    empty_placed (s := start (entry l r s)) (L := 305) raw empty rfl (here coin) le_rfl
  have ticks : 5*(1-hot (sample l r).c 1)+8*1+63 = (76 : ℕ) := by
    norm_num [sample, hot]
  rw [ticks] at path
  have le : (sample l r).stop ≤ 263 := (empty_ticks empty).2.2.1.le
  exact ⟨y, path, ret.pc, ptr, top, row 0, zero, idx, score,
    (after_stop raw.layout ret.paid.frame _ le).trans (tail s l r _ (by decide))⟩

/-- No input cells above the register bank are needed at zero dimension. -/
noncomputable def nullRequest (u v : ℕ) : Request 0 0 :=
  ⟨⟨7,3⟩, 0, 0, fun _ => false, List.replicate u 0, List.replicate v 0,
    258, 258, 258, 258, 258, 258⟩

theorem null_input (s : Memory) (u v : ℕ) :
    Raw (nullRequest u v) (load (nullRequest u v) s) := by
  refine ⟨by change 0 < 3; decide, ?_, regs .., fun _ i => Fin.elim0 i,
    fun _ i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  constructor <;> constructor <;> simp [nullRequest]

theorem rank_zero (s : Memory) :
    ∃ y, run (host coin) 86 (start (load (nullRequest 1 1) s)) = PMF.pure y ∧
      y.pc = 305 ∧ y.mem 215 = 1 ∧ y.mem 258 = 0 ∧ y.mem 217 = 259 ∧ y.mem 225 = 259 ∧
      y.mem 259 = s 259 := by
  have a := null_input s 1 1
  have fit : Width (nullRequest 1 1) 0 := ⟨fun _ _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  obtain ⟨y, h⟩ := sparse_placed (s := start (load (nullRequest 1 1) s)) (L := 305)
    a fit (by decide) rfl (here coin) le_rfl
  have keys := h.result.result.integer.scan.scores
  have k0 := keys ⟨0, by decide⟩
  have key : y.mem 258 = 0 := k0.trans (by simp [ScoreRAM.scores, ScoreRAM.score])
  exact ⟨y, h.paid.span.run, h.pc, h.result.result.integer.count, key, h.result.ptrs.answer,
    h.result.ptrs.tail, (after_stop a.layout h.paid.frame 259 le_rfl).trans
      (outside _ s 259 (by decide))⟩

theorem one_over (s : Memory) :
    let a := start (load (nullRequest 1 2) s)
    ∃ z, run (host coin) 22 a = PMF.pure z ∧ z.pc = 30 ∧
      z.mem 210 = 0 ∧ z.mem 211 = 1 ∧ z.mem 212 = 512 ∧ z.mem 27 = 1 ∧
      Raw (nullRequest 1 2) z.mem ∧ ∀ i > 256, z.mem i = s i := by
  intro a
  obtain ⟨z, h, raw, _, pc, _, _, flag, power, meter, _, _, high, _⟩ :=
    dense_handoff (s := a) (null_input s 1 2) (by decide) rfl (here coin)
  exact ⟨z, h.paid.span.run, pc, flag, power, meter, h.tested.decision.2.2.2, raw,
    fun i hi => (high i hi).trans (outside _ s i (by omega))⟩

#print axioms tie_output
#print axioms placed_tie
#print axioms placed_empty
#print axioms rank_zero
#print axioms one_over

end Test

end CVPRelease.OrientFork

