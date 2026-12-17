import ExactCVP.ReleaseGroupWinnerHeader

/-! # Saving the result and returning to the group caller -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)
open Spec (Basis)
open ScoreRAM (Traced scoreWidth)
open ScoreFold (Row Winner one_fits)
open CVPBase.Distance (key)

variable {m n w F j i v : ℕ} {W : Window} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {x : Row n} {c : Schedule}

/-- The scorer guarantees a bounded key. A separate resident witness
will supply the stronger coordinate invariant at the end. -/
theorem save_exact (room : 256 < W.hi) (on : s 215 = 1)
    (win : Winner W w B t (some x) s) (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ u, Traced W (block saveOps) s u 3 saveWrites (List.replicate 3 none) ∧
      u 183 = 1 ∧ u 184 = (x.1 : ℤ) ∧ u 185 = key B t x.2 := by
  have tag : s 216 = 1 := win.tag
  obtain ⟨ptr,val⟩ := win.payload x rfl
  obtain ⟨loc,fit⟩ := win.valid x rfl
  have one : 1 ≤ (W.env 0).width := one_fits room
  have addr : bits (s 217) ≤ (W.env 0).width := by
    rw [ptr]
    exact address_word ((Nat.le_add_right ..).trans loc.finish)
  have bound : bits (s 218) ≤ (W.env 0).width := val.symm ▸ fit.trans wide
  have safe : safeBlock W saveOps s := by
    simp [saveOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, tag, on, addr, bound]
    omega
  have wr : writesIn saveWrites saveOps s := by
    simp [saveOps, writesIn, lower, Op.writeAddress, saveWrites]
  refine ⟨_, ⟨ExactRun.ofBlock saveOps safe wr, rfl,
    Observed.ops _ (by simp [saveOps, lower]) rfl⟩, ?_, ?_, ?_⟩ <;>
    simp [saveOps, evalBlock, lower, Op.eval, Finsupp.update_apply, tag, ptr, val, on]

/-- The total group count bounds both counters throughout the loop. -/
def controlWidth (c : Schedule) (v groups : ℕ) := c.h.size + v.size + groups.size

/-- The registers overwritten after the save. -/
structure Restored (c : Schedule) (F n v j i : ℕ) (s : Memory) : Prop where
  frontier : s 173 = (F : ℤ)
  index : s 172 = ((j+1 : ℕ) : ℤ)
  remaining : s 186 = (i : ℤ)
  cols : s 132 = (n : ℤ)
  param : s 133 = (c.h : ℤ)
  count : s 134 = (v : ℤ)

theorem finish_safe (room : 256 < W.hi) (dim : n ≤ W.hi) (on : s 215 = 1)
    (h : Control c W.hi n v j (i+1) s)
    (wide : controlWidth c v (j+i+1) ≤ (W.env 0).width) :
    safeBlock W finishOps s := by
  have one : 1 ≤ (W.env 0).width := one_fits room
  unfold controlWidth at wide
  have free : bits (s 111) ≤ (W.env 0).width := by rw [h.free]; exact address_word le_rfl
  have cols : bits (s 174) ≤ (W.env 0).width := by rw [h.cols]; exact address_word dim
  have count : bits (s 178) ≤ (W.env 0).width := by
    rw [h.count]
    change v.size ≤ _
    omega
  have param : bits (s 188) ≤ (W.env 0).width := by
    rw [h.param]
    change c.h.size ≤ _
    omega
  have idx : bits (s 172) ≤ (W.env 0).width := by
    rw [h.index]
    exact (Nat.size_le_size (show j ≤ j+i+1 by omega)).trans (by omega)
  have left : bits (s 186) ≤ (W.env 0).width := by
    rw [h.remaining]
    exact (Nat.size_le_size (show i+1 ≤ j+i+1 by omega)).trans (by omega)
  simp [finishOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, memoryAddresses,
    operands, Finsupp.update_apply, on, free, idx, left, cols, count, param]
  omega

theorem finish_exact (room : 256 < W.hi) (dim : n ≤ W.hi) (on : s 215 = 1)
    (h : Control c W.hi n v j (i+1) s)
    (wide : controlWidth c v (j+i+1) ≤ (W.env 0).width) :
    ∃ u, Traced W (block finishOps) s u 6 finishWrites (List.replicate 6 none) ∧
      Restored c W.hi n v j i u := by
  have wr : writesIn finishWrites finishOps s := by
    simp [finishOps, writesIn, lower, Op.writeAddress, finishWrites]
  have safe := finish_safe room dim on h wide
  refine ⟨_, ⟨ExactRun.ofBlock finishOps safe wr, rfl,
    Observed.ops _ (by simp [finishOps, lower]) rfl⟩, ?_⟩
  constructor <;>
    simp [finishOps, evalBlock, lower, Op.eval, Finsupp.update_apply, on,
      h.free, h.index, h.remaining, h.cols, h.param, h.count]

/-- Until the final block, even the two group counters are preserved. -/
theorem Control.before_finish (h : Control c F n v j i s)
    (fr : SameOutside ((headerWrites ∪ ScoreFold.updateWrites) ∪ saveWrites) s u) :
    Control c F n v j i u :=
  ⟨(fr 111 (by decide)).trans h.free, (fr 174 (by decide)).trans h.cols,
    (fr 178 (by decide)).trans h.count, (fr 188 (by decide)).trans h.param,
    (fr 172 (by decide)).trans h.index, (fr 186 (by decide)).trans h.remaining⟩

#print axioms save_exact
#print axioms finish_safe
#print axioms finish_exact
#print axioms Control.before_finish

end CVPRelease.GroupWinner
