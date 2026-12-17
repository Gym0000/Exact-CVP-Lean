import ExactCVP.ReleaseKeyRowSetup

/-! # The complete physical circular key -/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {w : Window} {s u : Memory}

/-- The root skips both the power loop and the matrix scan. -/
def dispatch : Text := .ifPos r[212] (.seq prepare (scan upperText)) .skip

/-- Append the suffix length to the unprocessed part, then scan for parity. -/
def finish : Text := .seq (.atom (.add r[30] r[30] r[211])) (scan parityText)

/-- Fixed code for all dimensions, placements and signed inputs. -/
def text : Text := .seq (block headOps) (.seq dispatch finish)

theorem clean : coinFree (lowered text) = true := rfl

namespace Request

variable (a : Request)

/-- The number of already written words after the conditional. -/
def filled := if a.j = 0 then 0 else a.rows
def pending := if a.j = 0 then a.rows else 0

def dispatchCost := (if a.j = 0 then 0 else prepareCost a + scanCost a.rows (upperCost a.m)) + 3

/-- Instruction bound distinguishing the much cheaper root path. -/
def ticks := 4 + (a.dispatchCost + (1 + scanCost (a.pending + a.m) 4))

theorem ticks_root (hj : a.j = 0) : a.ticks = 12*a.n + 11 := by
  simp only [ticks, dispatchCost, pending, hj, ite_true, scanCost, n]
  ring

theorem ticks_pos (hj : 0 < a.j) :
    a.ticks = a.rows * (12*a.m + 28) + 12*a.m + 6*a.exponent + 25 := by
  simp only [ticks, dispatchCost, pending, ite_eq_right hj.ne', prepareCost, scanCost, upperCost]
  ring

end Request

/-- A uniform polynomial in the flat length, suffix length and level. -/
def budget (n m j : ℕ) := n * (12*m + 28) + 6*j + 31

theorem ticks_le (a : Request) : a.ticks ≤ budget a.n a.m a.j := by
  unfold budget
  by_cases hj : a.j = 0
  · rw [a.ticks_root hj, Nat.mul_add a.n]
    omega
  · rw [a.ticks_pos (Nat.pos_of_ne_zero hj), Request.n, Nat.add_mul, Nat.mul_add a.m]
    have := a.exponent_le
    omega

theorem dispatch_run (l : Layout a w) (h : Start a s) :
    Runs w dispatch s a.dispatchCost (writes a) (Cursor a a.filled a.pending) := by
  have lvl := h.cursor.input.level
  apply Loop.branch_run l.room (work_sub_writes (by simp [work, show ctl = 256 from rfl]))
  · change bits (s 212) ≤ _
    rw [lvl, Setup.bits_nat]
    exact (Setup.size_self _).trans (by have := l.wide; omega)
  · intro v hv
    have ctrl : ctl ∈ work := by simp [work, show ctl = 256 from rfl]
    exact hv.frame l ((SameOutside.refl work v).update ctrl 1)
  · intro pos
    change 0 < s 212 at pos
    have hj : 0 < a.j := by omega
    simp only [Request.filled, Request.pending, ite_eq_right hj.ne']
    exact (prepare_run l hj h).seq_same (fun _ _ hv => upperScan_run l hj hv.1 hv.2)
  · intro neg
    change ¬0 < s 212 at neg
    have hj : a.j = 0 := by omega
    simp only [Request.filled, Request.pending, hj, ite_true]
    exact Runs.skip w s (writes a) h.cursor

private theorem extend_run (l : Layout a w) (h : Cursor a a.filled a.pending s) :
    Runs w (.atom (.add r[30] r[30] r[211])) s 1 (writes a)
      (Cursor a a.filled (a.pending+a.m)) := by
  have room := l.room
  have top := l.n_le
  unfold Request.n at top
  have pm : a.pending ≤ a.rows := by unfold Request.pending; split <;> omega
  have wc : bits (s 30) ≤ (w.env 0).width := by
    rw [h.count]
    exact address_word (by omega)
  have wm : bits (s 211) ≤ (w.env 0).width := by
    rw [h.input.cols]
    exact address_word (by omega)
  have run : Runs w (.atom (.add r[30] r[30] r[211])) s 1 {30}
      (fun v => v 30 = ((a.pending+a.m : ℕ) : ℤ)) := by
    apply Runs.atom
    · simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, wc, wm]
      omega
    · simp [Named.Op.lower, Op.writeAddress]
    · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, h.count, h.input.cols]
  have sub : ({30} : Finset ℕ) ⊆ writes a := by simp [writes, scratch]
  apply run.mono sub le_rfl
  intro v f hv
  refine ⟨h.input.frame l (f.mono sub), hv, (f 31 (by decide)).trans h.index,
    fun i hi => (f _ ?_).trans (h.done i hi)⟩
  have := l.dstLow
  simp only [Finset.mem_singleton]
  omega

theorem finish_run (l : Layout a w) (h : Cursor a a.filled a.pending s) :
    Runs w finish s (1 + scanCost (a.pending + a.m) 4) (writes a) (Cursor a a.n 0) := by
  apply (extend_run l h).seq_same
  intro v _ hv
  apply parityScan_run l hv
  · unfold Request.filled
    split <;> omega
  · unfold Request.filled Request.pending Request.n
    split <;> omega

/-- The complete output, with the immutable portion of the ABI made explicit. -/
structure Result (a : Request) (s u : Memory) : Prop where
  vector : ∀ i : Fin a.n, u (a.dst + i.val) =
    RouteKey.vectorKey a.M (Shear.order a.d a.m) a.j a.x i
  input : Stored a u
  kept : ∀ p, 210 ≤ p → p ≤ 255 → u p = s p

/-- The branch-sensitive bound for the real RAM run. -/
theorem run_ticks (l : Layout a w) (h : Stored a s) :
    Runs w text s a.ticks (writes a) (Result a s) := by
  have path := (head_run l h).seq_same (t₂ := .seq dispatch finish)
    (j := a.dispatchCost + (1 + scanCost (a.pending + a.m) 4)) (next := Cursor a a.n 0)
    (fun _ _ hv => (dispatch_run l hv).seq_same (fun _ _ hu => finish_run l hu))
  apply path.result
  exact fun _ f hv => ⟨fun i => hv.done i i.isLt, hv.input,
    fun p hp hq => f p (l.reg p hp hq)⟩

/-- Uniform refinement with prefix write confinement at arbitrary placement. -/
theorem keyRow_run (l : Layout a w) (h : Stored a s) :
    Runs w text s (budget a.n a.m a.j) (writes a) (Result a s) :=
  (run_ticks l h).mono Finset.Subset.rfl (ticks_le a) (fun _ _ hv => hv)

theorem Result.words (h : Result a s u) : WordsAt u a.dst (List.ofFn a.key) := by
  intro i
  have hi : i.val < a.n := by simpa using i.isLt
  simpa [List.get_eq_getElem] using h.vector ⟨i.val,hi⟩

theorem Result.range (h : Result a s u) (i : Fin a.n) :
    0 ≤ u (a.dst+i.val) ∧ u (a.dst+i.val) < (2 : ℤ) ^ RouteKey.residueBits a.j := by
  rw [h.vector]
  exact RouteKey.vectorKey_range ..

end CVPRelease.KeyRow
