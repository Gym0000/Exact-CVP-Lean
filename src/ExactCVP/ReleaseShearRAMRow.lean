import ExactCVP.ReleaseShearRAMLoop

/-! # Diagonal product, offset and complete single-row execution -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

theorem diagonal_run (b : Bounds W p x w) (d : Active p x m) :
    Runs W (block diagonalOps) m 4 (bankSet 70) (fun u =>
      u 50 = (x.i.val : ℤ) ∧ u 62 = (x.i.val : ℤ) ∧ u 64 = 1 ∧ u 65 = 0) := by
  have wr : writesIn (bankSet 70) diagonalOps m := by
    simp [diagonalOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block diagonalOps ?_ wr ⟨?_,?_,?_,?_⟩
  · have room := b.layout.room
    have wi := address_word (w := W) (x.i.isLt.le.trans b.layout.len)
    have one : 1 ≤ (W.env 0).width := by simp [Window.env]
    simp at wi
    simp [diagonalOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, d.index]
    omega
  all_goals simp [diagonalOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, d.index]

structure Initial (p : Pointers) (x : Row n) (m : Memory) : Prop where
  live : Live p x m
  ptr : m 61 = (p.dst : ℤ)
  col : m 62 = 0
  left : m 63 = (n : ℤ)
  num : m 20 = x.b

theorem head_run (b : Bounds W p x w) (d : Active p x m) (den : m 55 = x.divisor)
    (one : m 64 = 1) (zero : m 65 = 0) :
    Runs W (block headOps) m 5 (bankSet 70) (Initial p x) := by
  have hi := b.layout.target.high
  have sep : ∀ {i : ℕ}, i ≤ 65 → p.target ≠ i := by intro i le; omega
  have wr : writesIn (bankSet 70) headOps m := by
    simp [headOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block headOps ?_ wr ⟨⟨d.keep b.layout le_rfl (evalBlock_frame wr),?_,?_,?_⟩,
    ?_,?_,?_,?_⟩
  · have room := b.layout.room
    have top := b.layout.top
    have lim := b.layout.target.top
    have wa := address_word (w := W) (show p.target ≤ W.hi by omega)
    have wp := address_word (w := W) (show p.dst ≤ W.hi by omega)
    have wn := address_word b.layout.len
    have wt := b.fits.target.trans b.small
    have wd := b.fits.den.trans b.word
    simp at wa wp wn
    simp (disch := decide) [headOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, zero, den, d.dest, d.targetPtr, d.count,
      sep, d.target]
    omega
  all_goals simp (disch := decide) [headOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    one, zero, den, d.dest, d.targetPtr, d.count, sep, d.target]

/-- The shared divisor is obtained by running the product code at (i,i).
The signed offset is loaded directly from the selected target word. -/
theorem start_run (b : Bounds W p x w) (d : Active p x m) :
    Runs W start m (4 + (7 + 5)) (bankSet 70) (Initial p x) := by
  apply (diagonal_run b d).seq_same
  intro u f diag
  have active := d.keep b.layout le_rfl f
  have sub := product_sub.trans (bank_le (by decide : 60 ≤ 70))
  refine thenRun (product_run b active x.i x.i diag.1 diag.2.1) sub ?_
  intro v g prod
  exact head_run b (active.keep b.layout le_rfl (g.mono sub)) prod
    ((g _ (by simp)).trans diag.2.2.1) ((g _ (by simp)).trans diag.2.2.2)

theorem header_run (b : Bounds W p x w) (d : Active p x m) :
    Runs W header m (headTicks n w) (footprint 70 p.dst (rowLen n)) (Cursor p x 0 n) := by
  have high := b.layout.dst
  have lim : p.dst+2 ≤ p.dst+rowLen n := by unfold rowLen; omega
  unfold header headTicks
  refine thenRun (start_run b d) (bank_sub le_rfl) ?_
  intro u _ a
  have sz := b.fits.target.trans (show w ≤ width n w by unfold width; omega)
  refine thenRun (normalize_run b a.num a.live.den a.live.zero sz) (bank_sub (by decide)) ?_
  intro v f pair
  have live := a.live.keep b.layout f
  have ptr := (f 61 (by simp)).trans a.ptr
  have put := put_run high (lim.trans b.layout.top) b.word ptr live.one pair
  apply put.mono (put_sub le_rfl lim) le_rfl
  intro z g h
  refine ⟨put_keeps live b.layout le_rfl lim g, h.2, ?_, ?_, ⟨h.1, fun _ hj => by omega⟩⟩
  · exact (g 62 (by rw [mem_put]; omega)).trans ((f 62 (by simp)).trans a.col)
  · exact (g 63 (by rw [mem_put]; omega)).trans ((f 63 (by simp)).trans a.left)

/-- The cursor is already the first free address for the next row. -/
theorem core_final (b : Bounds W p x w) (d : Active p x m) :
    Runs W core m (coreTicks n w) (footprint 70 p.dst (rowLen n))
      (fun u => WordsAt u p.dst x.words ∧ u 61 = ((p.dst+rowLen n : ℕ) : ℤ)) := by
  apply (header_run b d).seq_same
  intro u _ h
  apply (columns_final b h).result
  intro v _ c
  refine ⟨c.filled.words, ?_⟩
  rw [c.ptr]
  unfold CenterRAM.slot rowLen
  omega

theorem core_run (b : Bounds W p x w) (d : Active p x m) :
    Runs W core m (coreTicks n w) (footprint 70 p.dst (rowLen n))
      (fun u => WordsAt u p.dst x.words) :=
  (core_final b d).result fun _ _ h => h.1

theorem setup_run (b : Bounds W p x w) (d : Input p x m) :
    Runs W (block setupOps) m 5 (bankSet 76) (Active p x) := by
  have wr : writesIn (bankSet 76) setupOps m := by
    simp [setupOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block setupOps ?_ wr
    ⟨d.toData.frame b.layout (by decide : 76 ≤ 100)
      ((evalBlock_frame wr).mono (bank_sub le_rfl)),?_,?_,?_,?_⟩
  · have room := b.layout.room
    have top := b.layout.top
    have row := b.layout.line.top
    have tar := b.layout.target.top
    have wa := address_word (w := W) (show p.target ≤ W.hi by omega)
    have wp := address_word (w := W) (show p.dst ≤ W.hi by omega)
    have wl := address_word (w := W) (show p.line ≤ W.hi by omega)
    have wi := address_word (w := W) (x.i.isLt.le.trans b.layout.len)
    simp at wa wp wl wi
    simp [setupOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, d.index, d.linePtr, d.targetPtr, d.dest]
    omega
  all_goals simp [setupOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    d.index, d.linePtr, d.targetPtr, d.dest]

/-- Generic fixed-text row theorem in any sufficiently large caller window.
Only the inputs, locations and positive diagonal product are constrained. -/
theorem runs (b : Bounds W p x w) (d : Input p x m) :
    Runs W text m (ticks n w) (writes p.dst n) (fun u => WordsAt u p.dst x.words) := by
  unfold text ticks writes
  refine thenRun (setup_run b d) (bank_sub le_rfl) ?_
  intro u _ h
  exact (core_run b h).mono (foot_le (by decide) le_rfl le_rfl) le_rfl (fun _ _ v => v)

/-- Includes the read-only descriptors and arbitrary unrelated high storage,
also for prefixes of the placed execution. -/
theorem placed {s : State} (b : Bounds W p x w) (d : Input p x s.mem)
    (live : s.halted = false) :
    ∃ z k, WeighAll.Charged W text s (ticks n w) (writes p.dst n)
      (fun u => WordsAt u p.dst x.words)
      (fun u => Input p x u ∧ WeighAll.HighFrame s.mem (rg p.dst (rowLen n)) u) z k := by
  apply WeighAll.charged clean live (runs b d)
  intro u f
  refine ⟨d.frame b.layout f, fun a high h => f _ ?_⟩
  rw [writes, mem_footprint]
  rw [mem_rg] at h
  omega

#print axioms core_run
#print axioms runs
#print axioms placed
end CVPRelease.ShearRAM
