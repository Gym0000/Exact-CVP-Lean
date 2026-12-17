import ExactCVP.ReleaseTinyFrontCode

/-!
# Reset and row-major copy

Register 248 still contains the exhausted count. The zero-cut call reads
247, but never 248. We establish its actual register preconditions and
compose the five parts of the original ProjectRows image directly.
-/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {s u v : Memory}

/-- The live part of the header between reset and projection. -/
structure CutArgs (a : Bases) (m n : ℕ) (D : ℤ) (v : Memory) : Prop where
  rank : v 240 = (n : ℤ)
  rows : v 241 = (m : ℤ)
  den : v 243 = D
  cols : v 244 = (a.cols : ℤ)
  change : v 245 = (a.change : ℤ)
  free : v 246 = (a.free : ℤ)
  index : v 247 = 0
  zero : v 255 = 0

theorem CutArgs.keep (args : CutArgs a m n D s)
    (fr : ∀ i, 240 ≤ i → i ≤ 255 → u i = s i) : CutArgs a m n D u :=
  ⟨(fr _ (by decide) (by decide)).trans args.rank,
   (fr _ (by decide) (by decide)).trans args.rows,
   (fr _ (by decide) (by decide)).trans args.den,
   (fr _ (by decide) (by decide)).trans args.cols,
   (fr _ (by decide) (by decide)).trans args.change,
   (fr _ (by decide) (by decide)).trans args.free,
   (fr _ (by decide) (by decide)).trans args.index,
   (fr _ (by decide) (by decide)).trans args.zero⟩

theorem packed_keep {p : ℕ} (hi : 257 ≤ p) (data : GramRAM.Packed s p X y)
    (fr : ∀ j, 257 ≤ j → u j = s j) : GramRAM.Packed u p X y :=
  fun j hj i => (fr _ (by omega)).trans (data j hj i)

theorem reset_exact (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (w : ℕ) :
    ∃ u, ExactRun (window a m n w) (block resetOps) s u 1 resetWrites ∧
      CutArgs a m n D u ∧ GramRAM.Packed u a.cols X y ∧ u 248 = s 248 := by
  have room : 256 < (window a m n w).hi := ((raw_layout lay).cache w).room
  have safe : safeBlock (window a m n w) resetOps s := by
    simp [resetOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn resetWrites resetOps s := by
    simp [resetOps, writesIn, resetWrites, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock resetOps safe wr
  refine ⟨_, path, ?_, packed_keep (by have := lay.colsHigh; omega) data
    (fun j hj => path.frame j (by rw [resetWrites, Finset.mem_singleton]; omega)),
    path.frame 248 (by decide)⟩
  exact ⟨(path.frame _ (by decide)).trans header.rank, (path.frame _ (by decide)).trans header.rows,
    (path.frame _ (by decide)).trans header.den, (path.frame _ (by decide)).trans header.cols,
    (path.frame _ (by decide)).trans header.change, (path.frame _ (by decide)).trans header.next,
    by simp [resetOps, evalBlock, Named.Op.lower, eval], (path.frame _ (by decide)).trans header.zero⟩

/-- Install the five cut arguments, reading the zero written by reset. -/
theorem cut_setup {W : Window} (gl : GramRAM.GramLayout W a.free a.cols m n)
    (args : CutArgs a m n D s) (data : GramRAM.Packed s a.cols X y) :
    ∃ u, ExactRun W (block ProjectRows.cutOps) s u 5 ProjectRows.cutRegs ∧
      CutGram.CutInput a.free a.cols X y 0 u := by
  have room := gl.room
  have top := gl.pEnd
  have src := gl.qEnd
  rw [Nat.succ_mul] at top
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wf : addressBits a.free ≤ (W.env 0).width := address_word (i := a.free) (by omega)
  have wx : addressBits a.cols ≤ (W.env 0).width := address_word (i := a.cols) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word gl.count
  have safe : safeBlock W ProjectRows.cutOps s := by
    simp [ProjectRows.cutOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.rows, args.free, args.cols, args.rank,
      args.index, args.zero, wm, wf, wx, wn, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn ProjectRows.cutRegs ProjectRows.cutOps s := by
    simp [ProjectRows.cutOps, writesIn, ProjectRows.cutRegs, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock ProjectRows.cutOps safe wr
  have packed := packed_keep gl.qLow.le data (u := evalBlock ProjectRows.cutOps s)
    (fun i hi => path.frame i (by
      simp only [ProjectRows.cutRegs, Finset.mem_insert, Finset.mem_singleton]
      omega))
  refine ⟨_, path, ⟨?_, ?_, ?_, ?_, packed⟩, ?_⟩ <;>
    simp [ProjectRows.cutOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.rows, args.free, args.cols, args.rank, args.index, args.zero]

/-- Run the unchanged 132 instructions in the enlarged common window. -/
theorem project_exact (args : CutArgs a m n D s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (pos : 0 < n) (dim : n ≤ m)
    (ind : LinearIndependent ℚ (GramCore.basis X).col) (small : GramRAM.Small w X y)
    (den : bits D ≤ w) :
    ∃ u, ExactRun (window a m n w) ProjectRows.projectText s u
        (ProjectRows.ticks m n 0) (ProjectRows.writes a m n 0) ∧
      ProjectRows.Output a X y D 0 u ∧ Edge.TableAt u (q a m n) (Xrow X) := by
  have gl := gram_layout lay pos dim w
  have tl := transpose_layout lay w
  obtain ⟨b, setup, input⟩ := cut_setup gl args data
  obtain ⟨r, cut, done⟩ := CutGram.cut_exact gl input (Nat.zero_le _) ind small le_rfl
  have high := gl.pLow
  have denR : r 243 = D :=
    (cut.frame _ (by rw [CutGram.mem_writes]; omega)).trans
      ((setup.frame _ (by decide)).trans args.den)
  have zero : r 255 = 0 :=
    (cut.frame _ (by rw [CutGram.mem_writes]; omega)).trans
      ((setup.frame _ (by decide)).trans args.zero)
  obtain ⟨e, prep, src, prod⟩ :=
    ProjectRows.suffix_setup gl (Nat.zero_le _) dim done zero denR den le_rfl
  obtain ⟨mat, tgt⟩ := ProjectRows.fits_suffix (a := a) done.magnitude dim
  obtain ⟨g, copy, cache⟩ := ColumnRAM.transpose_trace tl src mat tgt
  have start := tl.high
  have zeroG : g 255 = 0 :=
    (copy.frame _ (by rw [ColumnRAM.mem_transpose]; omega)).trans
      ((prep.frame _ (by decide)).trans zero)
  have prodG : g 235 = GramRebase.scale X y D 0 :=
    (copy.frame _ (by rw [ColumnRAM.mem_transpose]; omega)).trans prod
  have upper : m ≤ (window a m n w).hi := by
    have bound := gl.pEnd
    rw [Nat.succ_mul] at bound
    omega
  obtain ⟨u, finish, out⟩ := ProjectRows.export_exact tl upper dim cache zeroG prodG
  have stages : ProjectRows.Stages (window a m n w) a X y D 0 w dim s b r e g u :=
    ⟨setup, input, cut, done, prep, src, prod, copy.toExactRun, cache, finish, out⟩
  exact ⟨u, stages.path, out, (zero_cut X y) ▸ out.table⟩

#print axioms reset_exact
#print axioms cut_setup
#print axioms project_exact
end CVPRelease.TinyFront
