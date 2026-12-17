import ExactCVP.ReleaseKeyRowScan

/-! # Computing the circular cut and the common modulus -/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {w : Window} {s u : Memory}

/-- Set the traversal length to the height, with the cursor at zero. -/
def headOps : Ops :=
  [.const r[26] 15, .mul r[24] r[26] r[210], .const r[31] 0, .add r[30] r[24] r[31]]

/-- At positive levels the block count is j + 12. Keep the residual length in 23,
and include the key's extra factor of two in the countdown supplied to 20. -/
def circleOps : Ops :=
  [.const r[25] 12, .add r[25] r[212] r[25],
   .emod r[23] r[25] r[26], .mul r[23] r[23] r[210],
   .ediv r[20] r[25] r[26], .const r[27] 1, .add r[20] r[20] r[27]]

def prepare : Text := .seq (block circleOps) Setup.powText

structure Start (a : Request) (s : Memory) : Prop where
  cursor : Cursor a 0 a.rows s
  height : s 24 = a.rows
  fifteen : s 26 = 15

theorem head_run (l : Layout a w) (h : Stored a s) :
    Runs w (block headOps) s 4 (writes a) (Start a) := by
  have room := l.room
  have top := l.n_le
  unfold Request.n Request.rows at top
  have wd := addr (w := w) (p := a.d) (by omega)
  have wh := address_word (w := w) (i := 15*a.d) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at wh
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have wf : bits (15 : ℤ) ≤ (w.env 0).width := show 4 ≤ _ by have := l.wide; omega
  have run : Runs w (block headOps) s 4 scratch (fun v =>
      v 30 = (a.rows : ℤ) ∧ v 31 = 0 ∧ v 24 = (a.rows : ℤ) ∧ v 26 = 15) := by
    apply Runs.block
    · simp [headOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, h.dim, wd, wh, zero, wf]
      omega
    · simp [headOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
    · simp [headOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.dim, Request.rows]
  apply run.mono scratch_sub le_rfl
  rintro v f ⟨count,idx,height,fifteen⟩
  exact ⟨Cursor.start (h.frame l (f.mono scratch_sub)) count idx, height, fifteen⟩

theorem blocks_pos (j : ℕ) (hj : 0 < j) : blocks j = j + 12 := by
  cases j with
  | zero => omega
  | succ j => rfl

private def circleWrites := rg 20 4 ∪ rg 25 3

private theorem circle_sub : circleWrites ⊆ scratch := by
  intro p
  simp only [circleWrites, scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

private theorem circle_run (l : Layout a w) (hj : 0 < a.j) (h : Start a s) :
    Runs w (block circleOps) s 7 circleWrites
      (fun v => v 20 = (a.exponent : ℤ) ∧ v 23 = (a.cut : ℤ)) := by
  have room := l.room
  have wide := l.wide
  have top := l.n_le
  unfold Request.n Request.rows at top
  have wd := addr (w := w) (p := a.d) (by omega)
  have wj : addressBits a.j ≤ (w.env 0).width := (Setup.size_self _).trans (by omega)
  have wb : bits ((a.j : ℤ) + 12) ≤ (w.env 0).width := by
    have h' := (Setup.size_self (a.j + 12)).trans (show a.j+12 ≤ (w.env 0).width by omega)
    simpa using (show bits (((a.j+12 : ℕ) : ℤ)) ≤ (w.env 0).width from h')
  have wq : bits (((a.j : ℤ) + 12) / 15) ≤ (w.env 0).width := by
    have h' := (Setup.size_self ((a.j+12)/15)).trans
      (show (a.j+12)/15 ≤ (w.env 0).width by omega)
    simpa [Int.natCast_ediv] using
      (show bits ((((a.j+12)/15 : ℕ) : ℤ)) ≤ (w.env 0).width from h')
  have wr : bits (((a.j : ℤ) + 12) % 15) ≤ (w.env 0).width := by
    have h' := (Setup.size_self ((a.j+12)%15)).trans
      (show (a.j+12)%15 ≤ (w.env 0).width by omega)
    simpa [Int.natCast_emod] using
      (show bits ((((a.j+12)%15 : ℕ) : ℤ)) ≤ (w.env 0).width from h')
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := show 1 ≤ _ by omega
  have w12 : bits (12 : ℤ) ≤ (w.env 0).width := show 4 ≤ _ by omega
  have w15 : bits (15 : ℤ) ≤ (w.env 0).width := show 4 ≤ _ by omega
  apply Runs.block
  · simp [circleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.cursor.input.dim, h.cursor.input.level,
      h.fifteen, wd, wj, wb, wq, wr, w1, w12, w15]
    omega
  · simp [circleOps, writesIn, Named.Op.lower, Op.writeAddress, circleWrites]
  · simp [circleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.cursor.input.dim, h.cursor.input.level, h.fifteen, Request.exponent, Request.cut,
      blocks_pos _ hj, Int.natCast_ediv, Int.natCast_emod]

def prepareCost (a : Request) := 7 + (1 + (a.exponent*6 + 3))

/-- One call to the physical doubling loop, independently of the number of rows. -/
theorem prepare_run (l : Layout a w) (hj : 0 < a.j) (h : Start a s) :
    Runs w prepare s (prepareCost a) (writes a) (fun v => Cursor a 0 a.rows v ∧ Scales a v) := by
  have wide := l.wide
  have powWidth : a.exponent + 1 ≤ (w.env 0).width := by have := a.exponent_le; omega
  have sub : Setup.loopWrites ⊆ scratch := by
    intro p
    simp only [Setup.loopWrites, scratch, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, mem_rg]
    omega
  have run := (circle_run l hj h).seq (t₂ := Setup.powText) (F := Setup.loopWrites)
    (j := 1 + (a.exponent*6 + 3)) (next := fun v => Scales a v) (by
      rintro v f ⟨count,cut⟩
      have height := (f 24 (by simp [circleWrites])).trans h.height
      apply (Setup.pow_run l.room (by omega) powWidth count).result
      exact fun _ g hv => ⟨hv, (g 23 (by decide)).trans cut, (g 24 (by decide)).trans height⟩)
  apply run.mono ((Finset.union_subset circle_sub sub).trans scratch_sub) le_rfl
  intro v f powers
  have hv := h.cursor.input.frame l
    (f.mono ((Finset.union_subset circle_sub sub).trans scratch_sub))
  exact ⟨Cursor.start hv
    ((f 30 (by simp [circleWrites, Setup.loopWrites])).trans h.cursor.count)
    ((f 31 (by simp [circleWrites, Setup.loopWrites])).trans h.cursor.index), powers⟩

end CVPRelease.KeyRow
