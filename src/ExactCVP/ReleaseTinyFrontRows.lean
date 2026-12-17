import ExactCVP.ReleaseTinyFrontProject

/-! # Save the signed arrays and set up the original packed input for RawCache -/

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

/-- The operands later needed for scoring, with both live pointers. -/
structure Scores (a : Bases) (X : Data m n) (y : Column m) (v : Memory) : Prop where
  rowPtr : v 250 = (q a m n : ℤ)
  targetPtr : v 251 = (ybase a m n : ℤ)
  table : Edge.TableAt v (q a m n) (Xrow X)
  target : Edge.RowAt v (ybase a m n) y

theorem Scores.keep (score : Scores a X y s) (lay : Layout L m n a)
    (reg : Regions a m n) (ptr : u 250 = s 250) (vec : u 251 = s 251)
    (fr : ∀ j, 257 ≤ j → j < f a m n → u j = s j) : Scores a X y u := by
  have row := reg.rowHigh
  have final := reg.rowEnd
  have tgt := reg.targetHigh
  have bound := reg.targetEnd
  have old := lay.transformation
  have le := free_le a m n
  refine ⟨ptr.trans score.rowPtr, vec.trans score.targetPtr, ?_, ?_⟩
  · intro i j
    have := mem_rg.mp (Edge.row_mem (q a m n) i j)
    exact (fr _ (by omega) (by omega)).trans (score.table i j)
  · intro i
    exact (fr _ (by omega) (by omega)).trans (score.target i)

theorem Scores.read (score : Scores a X y s) :
    Edge.TableAt s (s 250).toNat (Xrow X) ∧ Edge.RowAt s (s 251).toNat y := by
  rw [score.rowPtr, score.targetPtr, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨score.table, score.target⟩

structure Rows (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (u : Memory) : Prop where
  input : RawCache.Input a.cols a.change (f a m n) D X y u
  scores : Scores a X y u
  index : u 247 = 0
  zero : u 255 = 0

theorem raw_safe {W : Window} (lay : Layout L m n a)
    (top : f a m n ≤ W.hi) (args : CutArgs a m n D s)
    (out : ProjectRows.Output a X y D 0 s) : safeBlock W rawOps s := by
  have hi := lay.colsHigh
  have last := lay.matrix
  have change := lay.transformation
  have le := free_le a m n
  have stop := f_eq a m n
  have qtop : ProjectRows.q a m n 0 ≤ W.hi := by
    change q a m n ≤ W.hi
    omega
  have ntop : n ≤ W.hi := by omega
  have wp : addressBits (ProjectRows.q a m n 0) ≤ (W.env 0).width := address_word qtop
  have wf : addressBits (ProjectRows.frontier a m n 0) ≤ (W.env 0).width := address_word top
  have wn : addressBits n ≤ (W.env 0).width := address_word ntop
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wc : addressBits a.cols ≤ (W.env 0).width := address_word (i := a.cols) (by omega)
  have wu : addressBits a.change ≤ (W.env 0).width := address_word (i := a.change) (by omega)
  have prod : bits ((n : ℤ)*m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (i := n*m) (by omega)
  simp [rawOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, args.zero, args.rank, args.rows, args.cols,
    args.change, out.base, out.next, wp, wf, wn, wm, wc, wu, prod, show bits (0 : ℤ) = 0 from rfl]
  omega

theorem raw_exact (lay : Layout L m n a) (args : CutArgs a m n D s)
    (out : ProjectRows.Output a X y D 0 s) (data : GramRAM.Packed s a.cols X y)
    (table : Edge.TableAt s (q a m n) (Xrow X)) (clean : Guest.Clean (f a m n) s) (w : ℕ) :
    ∃ u, ExactRun (window a m n w) (block rawOps) s u 6 rawWrites ∧ Rows a X y D u := by
  have safe := raw_safe (W := window a m n w) lay (f_le ..) args out
  have wr : writesIn rawWrites rawOps s := by
    simp [rawOps, writesIn, rawWrites, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock rawOps safe wr
  have high (i : ℕ) (hi : 257 ≤ i) : evalBlock rawOps s i = s i :=
    path.frame _ (by simp only [rawWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  have low := lay.colsHigh
  have old := ProjectRows.free_high lay
  have hq : 257 ≤ q a m n := by rw [q_eq]; omega
  have hf : 257 ≤ f a m n := old.le.trans (free_le ..)
  have packed := packed_keep (by omega) data high
  refine ⟨_, path, ⟨⟨?_, ?_, ?_, (path.frame _ (by decide)).trans args.rank,
    (path.frame _ (by decide)).trans args.rows, (path.frame _ (by decide)).trans args.den⟩,
    raw_layout lay, packed, fun i hi => (high i (hf.trans hi)).trans (clean i hi)⟩,
    ⟨?_, ?_, fun i j => (high _ (by omega)).trans (table i j), packed.target⟩,
    (path.frame _ (by decide)).trans args.index, (path.frame _ (by decide)).trans args.zero⟩ <;>
    simp [rawOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.zero, args.rank, args.rows, args.cols, args.change, out.base, out.next, ybase, q, f]

/-- The first three paths meet at their actual return memories. -/
structure Copy (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (w : ℕ)
    (s b r u : Memory) : Prop where
  reset : ExactRun (window a m n w) (block resetOps) s b 1 resetWrites
  args : CutArgs a m n D b
  project : ExactRun (window a m n w) ProjectRows.projectText b r (ProjectRows.ticks m n 0)
    (ProjectRows.writes a m n 0)
  projected : ProjectRows.Output a X y D 0 r
  save : ExactRun (window a m n w) (block rawOps) r u 6 rawWrites
  result : Rows a X y D u

theorem Copy.path {b r : Memory} (p : Copy a X y D w s b r u) :
    ExactRun (window a m n w) rowsText s u (rowsTicks m n) (rowsWrites a m n) :=
  join (join p.reset p.project) p.save

theorem rows_exact (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (unused : Guest.Clean a.free s)
    (pos : 0 < n) (dim : n ≤ m) (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (den : bits D ≤ w) :
    ∃ b r u, Copy a X y D w s b r u := by
  obtain ⟨b, reset, args, packed, _⟩ := reset_exact header lay data w
  obtain ⟨r, project, out, table⟩ := project_exact args lay packed pos dim ind small den
  have fr := ProjectRows.preserved lay pos project.frame
  have old := ProjectRows.free_high lay
  have clean : Guest.Clean a.free b := fun i hi =>
    (reset.frame i (by rw [resetWrites, Finset.mem_singleton]; omega)).trans (unused i hi)
  obtain ⟨u, save, done⟩ := raw_exact lay (args.keep fr.registers) out (fr.packed lay packed)
    table (fr.clean clean) w
  exact ⟨b, r, u, reset, args, project, out, save, done⟩

/-- Both saved arrays survive even inside the Gram and cache loops. -/
theorem Rows.preserved (rows : Rows a X y D s) (lay : Layout L m n a)
    (pos : 0 < n) (fr : SameOutside (RawCache.writes (f a m n) m n) s u) :
    Scores a X y u := by
  have keep := RawCache.preserve (raw_layout lay).highFree rows.input.clean fr
  exact rows.scores.keep lay (regions lay pos)
    (keep.header _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (keep.header _ (by decide) (by decide) (by decide) (by decide) (by decide)) keep.high

#print axioms Scores.keep
#print axioms raw_safe
#print axioms raw_exact
#print axioms rows_exact
#print axioms Copy.path
#print axioms Rows.preserved
end CVPRelease.TinyFront
