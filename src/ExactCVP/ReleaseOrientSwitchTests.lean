import ExactCVP.ReleaseOrientSwitchClosed

/-! # Relocated boundary executions with stale low memory -/

namespace CVPRelease.OrientSwitch.Test

open LinftySVP.Algorithm (Program Memory State WellFormed run)
open LinftySVP.Algorithm.Structured (At)
open OrientFork (Request Raw read Caps)
open OrientFork.Test (load outside regs start xs ys table scores)
open ScoreFold.Test (vec basis target)
open Spec (Coeff)
open FlagImage (Stage)

/-- No contract can be inferred from this image. At the exercised
placement it either halts or loops after overwriting 129. -/
def opaqueSlot (pc : ℕ) : Program :=
  if pc = 30 then [.randBit 129, .jmpPos 129 (pc+1), .halt] else []

def host (body : Slot) : Program := [.halt] ++ program body 1 ++ [.halt]

theorem here (body : Slot) : At (host body) 1 (program body 1) := by
  have head : At (host body) 0 (([.halt] : Program) ++ program body 1) := (At.self _).left
  exact head.right

theorem addresses :
    (opaqueSlot 0).length = 0 ∧ (opaqueSlot 30).length = 3 ∧
    (program opaqueSlot 0).length = 303 ∧ (program opaqueSlot 1).length = 306 ∧
    densePC 1 = 30 ∧ foldPC opaqueSlot 1 = 33 ∧
    sparsePC opaqueSlot 1 = 161 ∧ exitPC opaqueSlot 1 = 307 ∧
    foldPC Spill.linked 1 = 52 ∧ sparsePC Spill.linked 1 = 180 ∧
    exitPC Spill.linked 1 = 326 := by
  rw [length, length]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

noncomputable def dirty : Memory :=
  Finsupp.single 19 52 + Finsupp.single 139 (-123) + Finsupp.single 209 (-99) +
  Finsupp.single 210 42 + Finsupp.single 212 (-2048) + Finsupp.single 217 (-23) +
  Finsupp.single 225 (2^160) + Finsupp.single 256 (-33) + Finsupp.single 257 31 +
  Finsupp.single 264 64

theorem fresh (i : ℕ) (hi : 265 ≤ i) : dirty i = 0 := by
  simp (disch := omega) only [dirty, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right, zero_add]

/-- Two distinct tied sums of coefficients, with aliasing between the
two tables and between the shift and original cleared matrix. -/
noncomputable def sample (q : ℕ) (l t : List (Coeff 1)) : Request 1 1 :=
  ⟨⟨7,q⟩, basis, target, fun _ => true, l, t, 265, 266, 267, 269, 267, 268⟩

noncomputable def data : Memory :=
  (((dirty.update 265 (-6)).update 266 0).update 267 1).update 268 (-2)

noncomputable def entry (q : ℕ) (l t : List (Coeff 1)) :=
  start (load (sample q l t) data)

theorem input {q : ℕ} (pos : 0 < q) {l t : List (Coeff 1)}
    (left : l = xs ∨ l = []) (right : t = ys ∨ t = []) :
    Raw (sample q l t) (entry q l t).mem ∧ High (sample q l t) ∧
    Guest.Clean 269 (entry q l t).mem := by
  have lay : OrientFork.Layout (sample q l t) := by
    rcases left with rfl | rfl <;> rcases right with rfl | rfl <;>
      constructor <;> constructor <;> simp [sample, xs, ys, Request.u, Request.v]
  have high : High (sample q l t) := by constructor <;> simp [sample]
  have after : Guest.Clean 269 (entry q l t).mem := by
    intro i hi
    change load _ _ i = _
    rw [outside _ _ _ (by omega)]
    simp (disch := omega) only [data, Finsupp.update_apply, ite_eq_right, fresh i (by omega)]
  refine ⟨⟨pos, lay, regs .., ?_, ?_, ?_, ?_, ?_⟩, high, after⟩
  · intro i j
    rcases left with rfl | rfl
    · change Fin 2 at i
      fin_cases i <;> fin_cases j <;> simp [entry, start, sample, outside, data,
        Finsupp.update_apply, xs, vec]
    · exact Fin.elim0 i
  · intro i j
    rcases right with rfl | rfl
    · change Fin 1 at i
      fin_cases i
      fin_cases j
      simp [entry, start, sample, outside, data, Finsupp.update_apply, ys, vec]
    · exact Fin.elim0 i
  · intro j
    fin_cases j
    simp [entry, start, sample, outside, data, Finsupp.update_apply, ActualTags.bitLift]
  · intro i j
    fin_cases i
    fin_cases j
    change load _ _ 267 = ScoreRAM.clearedX basis target 0 0
    rw [outside _ _ _ (by decide), ScoreFold.Test.cleared.1]
    simp [data, Finsupp.update_apply]
  · intro i
    fin_cases i
    change load _ _ 268 = ScoreRAM.clearedV basis target 0
    rw [outside _ _ _ (by decide), ScoreFold.Test.cleared.2]
    simp [data, Finsupp.update_apply]

theorem tie_output {q : ℕ} {u : Memory} (res : OrientFork.Searched (sample q xs ys) u) :
    u 269 = -5 ∧ u 270 = 1 ∧ u 271 = 9 ∧ u 272 = 9 ∧
    u 33 = 0 ∧ u 220 = 9 ∧ u 217 = 273 ∧ u 225 = 274 ∧ u 273 = -5 := by
  have sol : SparsePairs.Result (sample q xs ys).bases basis target xs ys
      (ActualTags.bitLift fun _ => true) u := res.result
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
  exact ⟨sums 0 0, sums 1 0, keys 0, keys 1, index, key, res.ptrs.answer, res.ptrs.tail, copy 0⟩

/-- Equality takes the sparse jump and the first minimum survives. -/
theorem placed_tie (Z : Program) (T : ℕ → ℕ) :
    let a := entry 3 xs ys
    let r := sample 3 xs ys
    ∃ z y, run (host opaqueSlot) 29 a = PMF.pure z ∧
      z.pc = 161 ∧ z.mem 210 = 1 ∧ z.mem 211 = 2 ∧ z.mem 212 = 1024 ∧ z.mem 27 = 0 ∧
      run (host opaqueSlot) 228 a = PMF.pure y ∧ y.pc = 307 ∧ y.halted = false ∧
      y.mem 269 = -5 ∧ y.mem 270 = 1 ∧ y.mem 271 = 9 ∧ y.mem 272 = 9 ∧
      y.mem 33 = 0 ∧ y.mem 220 = 9 ∧ y.mem 217 = 273 ∧ y.mem 225 = 274 ∧ y.mem 273 = -5 ∧
      Stage (host opaqueSlot) a (r.sparseCost r.inputBits 307)
        (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Output r opaqueSlot a)
        (PMF.pure ⟨r.choice, y, 228⟩) := by
  intro a r
  obtain ⟨raw, _, clean⟩ := input (by decide : 0 < 3) (.inl rfl) (.inl rfl)
  have tail : Guest.Clean r.stop a.mem := fun i le => clean i (by change 274 ≤ i at le; omega)
  have small : r.Small := by decide
  obtain ⟨z, y, h, ret, stage⟩ := sparse_call (s := a) raw small tail rfl (here opaqueSlot)
  obtain ⟨pc, flag, _⟩ := h.sparse_entry small
  obtain ⟨x, y', k₁, k₂, index, key, ptr, top, ans⟩ := tie_output ret.result
  exact ⟨z, y, h.paid.span.run, pc, flag, h.tested.decision.2.1, h.tested.decision.2.2.1,
    h.tested.decision.2.2.2, ret.paid.span.run, ret.next, ret.paid.live, x, y', k₁, k₂,
    index, key, ptr, top, ans, stage Z T⟩

theorem one_over :
    let s := entry 1 xs ys
    ∃ z, run (host opaqueSlot) 22 s = PMF.pure z ∧
      DenseEntry (sample 1 xs ys) opaqueSlot (host opaqueSlot) s z ∧ z.pc = 30 ∧
      z.mem 210 = 0 ∧ z.mem 211 = 1 ∧ z.mem 212 = 512 ∧ z.mem 27 = 1 ∧ z.mem 129 = 269 := by
  intro s
  obtain ⟨raw, high, clean⟩ := input (by decide : 0 < 1) (.inl rfl) (.inl rfl)
  obtain ⟨z, h, d⟩ := dense_handoff (s := s) raw high clean rfl (here opaqueSlot) (by decide)
  exact ⟨z, h.paid.span.run, d, d.site, d.flag, d.power, d.quota, d.excess, d.raw.regs.free⟩

theorem placed_empty (l t : List (Coeff 1))
    (cases : (l = [] ∧ t = ys) ∨ (l = xs ∧ t = []) ∨ (l = [] ∧ t = [])) :
    ∃ y, run (host opaqueSlot) 76 (entry 3 l t) = PMF.pure y ∧ y.pc = 307 ∧
      y.mem 217 = 269 ∧ y.mem 225 = 270 ∧ y.mem 269 = 0 ∧ Guest.Clean 270 y.mem ∧
      y.mem 33 = 0 ∧ y.mem 220 = 0 := by
  obtain ⟨raw, _, clean⟩ := input (l := l) (t := t) (by decide : 0 < 3)
    (cases.elim (fun h => .inr h.1) (fun h => h.imp And.left And.left))
    (cases.imp And.right (fun h => h.elim And.right And.right))
  have empty : (sample 3 l t).u = 0 ∨ (sample 3 l t).v = 0 := by
    rcases cases with ⟨rfl,_⟩ | ⟨_,rfl⟩ | ⟨rfl,_⟩ <;> simp [sample]
  obtain ⟨y, path, out, ptr, top, row, tail, idx, key⟩ :=
    empty_call (s := entry 3 l t) raw empty (fun i hi => clean i (by change 270 ≤ i at hi; omega))
      rfl (here opaqueSlot)
  have ticks : 5*(1-CVP.Parameters.hot (sample 3 l t).c 1)+8*1+63 = (76 : ℕ) := by
    norm_num [sample, CVP.Parameters.hot]
  rw [ticks] at path
  exact ⟨y, path, out.pc, ptr, top, row 0, tail, idx, key⟩

#print axioms opaqueSlot
#print axioms host
#print axioms addresses
#print axioms here
#print axioms fresh
#print axioms input
#print axioms tie_output
#print axioms placed_tie
#print axioms one_over
#print axioms placed_empty

end CVPRelease.OrientSwitch.Test
