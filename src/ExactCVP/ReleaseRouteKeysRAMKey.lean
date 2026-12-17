import ExactCVP.ReleaseRouteKeysRAMScan

/-!
# The exact clock of the imported KeyRow.text

We use the setup and extension block arguments of ReleaseKeyRowSetup
and ReleaseKeyRowRun with the exact doubling and digit loops. Neither
the entries of the binary matrix nor the signs of the row affect this clock.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag

namespace CVPRelease.RouteKeysRAM.Clock

open KeyRow
open CVP.CircleKeys
open LinftySVP.Algorithm renaming addressBits → addrBits
open Slots (Exact)
variable {a : Request} {w : Window} {s : Mem}

theorem head_exact (l : Layout a w) (h : Stored a s) :
    Exact w (block headOps) s 4 (writes a) (Start a) := by
  have room := l.room
  have top := l.n_le
  unfold Request.n Request.rows at top
  have wd := addr (w := w) (p := a.d) (by omega)
  have wh := address_word (w := w) (i := 15*a.d) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at wh
  have zero : mag (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have wf : mag (15 : ℤ) ≤ (w.env 0).width := show 4 ≤ _ by have := l.wide; omega
  have run : Exact w (block headOps) s 4 scratch (fun v =>
      v 30 = (a.rows : ℤ) ∧ v 31 = 0 ∧ v 24 = (a.rows : ℤ) ∧ v 26 = 15) := by
    apply Exact.block
    · simp [headOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
        memoryAddresses, operands, Finsupp.update_apply, h.dim, wd, wh, zero, wf]
      omega
    · simp [headOps, writesIn, Named.Op.lower, writeAddress, scratch]
    · simp [headOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.dim, Request.rows]
  apply run.mono scratch_sub
  rintro v f ⟨count,idx,height,fifteen⟩
  exact ⟨Cursor.start (h.frame l (f.mono scratch_sub)) count idx, height, fifteen⟩

private def circleWrites := rg 20 4 ∪ rg 25 3

private theorem circle_sub : circleWrites ⊆ scratch := by
  intro p
  simp only [circleWrites, scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

private theorem circle_exact (l : Layout a w) (hj : 0 < a.j) (h : Start a s) :
    Exact w (block circleOps) s 7 circleWrites
      (fun v => v 20 = (a.exponent : ℤ) ∧ v 23 = (a.cut : ℤ)) := by
  have room := l.room
  have wide := l.wide
  have top := l.n_le
  unfold Request.n Request.rows at top
  have wd := addr (w := w) (p := a.d) (by omega)
  have wj : addrBits a.j ≤ (w.env 0).width := (Setup.size_self _).trans (by omega)
  have wb : mag ((a.j : ℤ) + 12) ≤ (w.env 0).width := by
    have h' := (Setup.size_self (a.j + 12)).trans (show a.j+12 ≤ (w.env 0).width by omega)
    simpa using (show mag (((a.j+12 : ℕ) : ℤ)) ≤ (w.env 0).width from h')
  have wq : mag (((a.j : ℤ) + 12) / 15) ≤ (w.env 0).width := by
    have h' := (Setup.size_self ((a.j+12)/15)).trans
      (show (a.j+12)/15 ≤ (w.env 0).width by omega)
    simpa [Int.natCast_ediv] using
      (show mag ((((a.j+12)/15 : ℕ) : ℤ)) ≤ (w.env 0).width from h')
  have wr : mag (((a.j : ℤ) + 12) % 15) ≤ (w.env 0).width := by
    have h' := (Setup.size_self ((a.j+12)%15)).trans
      (show (a.j+12)%15 ≤ (w.env 0).width by omega)
    simpa [Int.natCast_emod] using
      (show mag ((((a.j+12)%15 : ℕ) : ℤ)) ≤ (w.env 0).width from h')
  have w1 : mag (1 : ℤ) ≤ (w.env 0).width := show 1 ≤ _ by omega
  have w12 : mag (12 : ℤ) ≤ (w.env 0).width := show 4 ≤ _ by omega
  have w15 : mag (15 : ℤ) ≤ (w.env 0).width := show 4 ≤ _ by omega
  apply Exact.block
  · simp [circleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.cursor.input.dim, h.cursor.input.level,
      h.fifteen, wd, wj, wb, wq, wr, w1, w12, w15]
    omega
  · simp [circleOps, writesIn, Named.Op.lower, writeAddress, circleWrites]
  · simp [circleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.cursor.input.dim, h.cursor.input.level, h.fifteen, Request.exponent, Request.cut,
      blocks_pos _ hj, Int.natCast_ediv, Int.natCast_emod]

theorem prepare_exact (l : Layout a w) (hj : 0 < a.j) (h : Start a s) :
    Exact w prepare s (prepareCost a) (writes a) (fun v => Cursor a 0 a.rows v ∧ Scales a v) := by
  have wide := l.wide
  have powWidth : a.exponent + 1 ≤ (w.env 0).width := by have := a.exponent_le; omega
  have sub : Setup.loopWrites ⊆ scratch := by
    intro p
    simp only [Setup.loopWrites, scratch, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, mem_rg]
    omega
  refine (circle_exact l hj h).seq (circle_sub.trans scratch_sub) ?_
  rintro v f ⟨count,cut⟩
  obtain ⟨u,path,power⟩ := PackRows.power_exact l.room powWidth count
  have g := path.frame
  have all := (f.mono circle_sub).trans (g.mono sub)
  have stored := h.cursor.input.frame l (all.mono scratch_sub)
  have keep (p : ℕ) (hp : 28 ≤ p) (hq : p < 256) : u p = s p := by
    refine (g p ?_).trans (f p ?_) <;>
      simp only [Setup.loopWrites, circleWrites, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, mem_rg] <;> omega
  have cur := Cursor.start stored ((keep 30 (by decide) (by decide)).trans h.cursor.count)
    ((keep 31 (by decide) (by decide)).trans h.cursor.index)
  have height := (f 24 (by simp [circleWrites])).trans h.height
  have scales : Scales a u :=
    ⟨power,(g 23 (by decide)).trans cut,(g 24 (by decide)).trans height⟩
  have run := path.enlarge (sub.trans (scratch_sub (a := a)))
  exact ⟨u,run.steps,⟨cur,scales⟩,run.frame,run.writes⟩

def dispatchTicks (a : Request) :=
  if a.j = 0 then 3 else 1 + (prepareCost a + upperScanTicks a.m a.rows a.cut a.rows)

theorem dispatch_exact (l : Layout a w) (h : Start a s) :
    Exact w dispatch s (dispatchTicks a) (writes a) (Cursor a a.filled a.pending) := by
  have lvl := h.cursor.input.level
  have wide : mag (s 212) ≤ (w.env 0).width := by
    rw [lvl,Setup.bits_nat]
    exact (Setup.size_self _).trans (by have := l.wide; omega)
  by_cases hj : a.j = 0
  · simp only [dispatchTicks,Request.filled,Request.pending,hj,ite_true]
    have ctrl : ctl ∈ work := by simp [work, show ctl = 256 from rfl]
    apply skipBranch (r := r[212]) (by change ¬0 < s 212; omega) l.room wide (work_sub_writes ctrl)
    exact h.cursor.frame l ((SameOutside.refl work s).update ctrl 1)
  · simp only [dispatchTicks,Request.filled,Request.pending,ite_eq_right hj]
    apply positive (r := r[212]) (by change 0 < s 212; omega) l.room wide
    have pos := Nat.pos_of_ne_zero hj
    exact (prepare_exact l pos h).seq Finset.Subset.rfl fun _ _ hv =>
      upperScan_exact l pos hv.1 hv.2

private theorem extend_exact (l : Layout a w) (h : Cursor a a.filled a.pending s) :
    Exact w (.atom (.add r[30] r[30] r[211])) s 1 (writes a)
      (Cursor a a.filled (a.pending+a.m)) := by
  have room := l.room
  have top := l.n_le
  unfold Request.n at top
  have pm : a.pending ≤ a.rows := by unfold Request.pending; split <;> omega
  have wc : mag (s 30) ≤ (w.env 0).width := by
    rw [h.count]
    exact address_word (by omega)
  have wm : mag (s 211) ≤ (w.env 0).width := by
    rw [h.input.cols]
    exact address_word (by omega)
  have run : Exact w (.atom (.add r[30] r[30] r[211])) s 1 {30}
      (fun v => v 30 = ((a.pending+a.m : ℕ) : ℤ)) := by
    apply atom
    · simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, instruction, operands, memoryAddresses, wc, wm]
      omega
    · simp [Named.Op.lower, writeAddress]
    · simp [Named.Op.lower, eval, Finsupp.update_apply, h.count, h.input.cols]
  have sub : ({30} : Finset ℕ) ⊆ writes a := by simp [writes, scratch]
  apply run.mono sub
  intro v f hv
  refine ⟨h.input.frame l (f.mono sub), hv, (f 31 (by decide)).trans h.index,
    fun i hi => (f _ ?_).trans (h.done i hi)⟩
  have := l.dstLow
  simp only [Finset.mem_singleton]
  omega

theorem finish_exact (l : Layout a w) (h : Cursor a a.filled a.pending s) :
    Exact w finish s (1 + scanCost (a.pending + a.m) 4) (writes a) (Cursor a a.n 0) := by
  apply (extend_exact l h).seq Finset.Subset.rfl
  intro v _ hv
  apply parityScan_exact l hv
  · unfold Request.filled
    split <;> omega
  · unfold Request.filled Request.pending Request.n
    split <;> omega

/-- The exact clock in terms of dimensions only. The last summand in
the positive case counts the longer path after the circular cut. -/
def keyTicks (d m j : ℕ) :=
  if j = 0 then 12*(15*d+m)+11
  else 15*d*(12*m+26) + (15*d - blocks j % 15*d) + 12*m + 6*(blocks j/15+1) + 23

theorem keyTicks_eq (a : Request) :
    keyTicks a.d a.m a.j = 4 + (dispatchTicks a + (1 + scanCost (a.pending+a.m) 4)) := by
  simp only [keyTicks, dispatchTicks, Request.pending, prepareCost, upperScanTicks, scanCost,
    Request.cut, Request.exponent, Request.rows, min_eq_right (Nat.sub_le _ _)]
  split <;> ring

theorem keyTicks_le (a : Request) : keyTicks a.d a.m a.j ≤ budget a.n a.m a.j := by
  apply le_trans _ (ticks_le a)
  rw [keyTicks_eq]
  unfold Request.ticks Request.dispatchCost dispatchTicks upperScanTicks scanCost upperCost
  rw [show 6 + (a.m * 12 + 3) + (7+4) + 5 + 3 = 12*a.m+28 by omega,
    Nat.mul_add a.rows, Nat.mul_add a.rows]
  split <;> omega

/-- Exact refinement of the original, unchanged fixed 79-instruction text. -/
theorem key_exact (l : Layout a w) (h : Stored a s) :
    Exact w KeyRow.text s (keyTicks a.d a.m a.j) (writes a) (Result a s) := by
  rw [keyTicks_eq]
  refine (head_exact l h).seq Finset.Subset.rfl ?_
  intro _ f₁ start
  refine (dispatch_exact l start).seq Finset.Subset.rfl ?_
  intro _ f₂ mid
  obtain ⟨v,p,r,f,q⟩ := finish_exact l mid
  have input := r.input
  exact ⟨v,p,⟨fun i => r.done i i.isLt,input,fun x lo hi => by
    have := l.reg x lo hi
    exact (f x this).trans ((f₂ x this).trans (f₁ x this))⟩,f,q⟩

end CVPRelease.RouteKeysRAM.Clock
