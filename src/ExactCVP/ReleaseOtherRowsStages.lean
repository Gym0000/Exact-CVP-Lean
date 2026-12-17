import ExactCVP.ReleaseOtherRowsLayout

/-! # From a physical source row to a physical MatVec input and image -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (slot_mem row_sub)

open Edge (Log Observed)
open LabelMaterial (locate locate_exact image_fits image_eq)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {i : Fin v}

structure Installed (b : Bases) (s : Memory) : Prop where
  one : s 231 = 1
  work : s 213 = (b.work : ℤ)
  flag : s 216 = 1

structure Ready (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (i : Fin v) (s : Memory) : Prop where
  input : Entry b C Y h s
  regs : Installed b s
  idx : s 233 = (i.val : ℤ)

theorem Ready.keep (r : Ready b C Y h i s) (l : Layout W b v m n)
    (fr : SameOutside (rowWrites b m n i) s z) : Ready b C Y h i z :=
  ⟨r.input.keep l (fr.mono (row_sub_writes ..)),
   ⟨(fr _ (l.row_fixed i (by decide) (by decide))).trans r.regs.one,
    (fr _ (l.row_fixed i (by decide) (by decide))).trans r.regs.work,
    (fr _ (l.row_fixed i (by decide) (by decide))).trans r.regs.flag⟩,
   (fr _ (l.row_fixed i (by decide) (by decide))).trans r.idx⟩

theorem Bounds.lift (a : Bounds w C Y h) (i : Fin v) : Fits (w+2) (lifted h (Y i)) :=
  fun j => Pass.value_bits .liftRow (a.rows i j) (a.shift j)

theorem Bounds.mat (a : Bounds w C Y h) : FitsTable (w+2) C.matrix :=
  fun i j => (a.matrix i j).trans (by omega)

theorem Bounds.image (a : Bounds w C Y h) (i : Fin v) :
    Fits (MatVec.sumWidth (w+2) n) (C.image (lifted h (Y i))) :=
  image_fits a.mat (a.lift i)

theorem Layout.lift (l : Layout W b v m n) (i : Fin v) :
    Pass.Layout W (b.rows+i.val*n) b.shift b.work n := by
  refine ⟨l.rows.row i, l.shift, l.work, ?_, l.shiftFree.mono_right Finset.subset_union_left⟩
  have sep := l.rowsFree.mono (row_sub _ _ i) Finset.subset_union_left
  intro j k _ eq
  exact Finset.disjoint_left.mp sep (slot_mem _ j) (eq.symm ▸ slot_mem _ k)

theorem Layout.image (l : Layout W b v m n) (i : Fin v) :
    MatVec.Layout W b.matrix b.work (b.out+i.val*m) m n :=
  ⟨l.matrix.high, l.work.high, (l.out.row i).high, l.matrix.bound, l.work.bound, (l.out.row i).bound,
    l.matrixFree.mono_right ((row_sub _ _ i).trans Finset.subset_union_right),
    l.separate.mono_right (row_sub _ _ i)⟩

theorem Layout.correct (l : Layout W b v m n) (i : Fin v) :
    Pass.Layout W (b.out+i.val*m) b.second (b.out+i.val*m) m :=
  ⟨l.out.row i, l.second, l.out.row i, fun _ _ _ => by omega,
    l.secondFree.mono_right ((row_sub _ _ i).trans Finset.subset_union_right)⟩

def liftLog (b : Bases) (Y : IntTable v n) (h : Fin n → ℤ) (i : Fin v) : Log :=
  [none, none] ++ Pass.liftRow.schedule (b.rows+i.val*n) b.shift b.work (Y i) h

def imageLog (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ)
    (i : Fin v) : Log :=
  [none, none] ++ MatVec.schedule b.matrix b.work (b.out+i.val*m) 1
    (Matrix.of C.matrix) (lifted h (Y i))

theorem lift_length (b : Bases) (Y : IntTable v n) (h : Fin n → ℤ) (i : Fin v) :
    (liftLog b Y h i).length = 2+Pass.ticks n := by
  rw [liftLog, List.length_append, Pass.schedule_length]
  rfl

theorem image_length (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (i : Fin v) :
    (imageLog b C Y h i).length = 2+MatVec.ticks m n := by
  rw [imageLog, List.length_append, MatVec.schedule_length]
  rfl

theorem row_low {E : Finset ℕ} (sub : E ⊆ rowTemps) (b : Bases) (m n : ℕ) (i : Fin v) :
    E ⊆ rowWrites b m n i := sub.trans Finset.subset_union_left

theorem locate_log (dst base idx dim : Fin 256) (s : Memory) :
    Observed (block (locate dst base idx dim)) s [none, none] :=
  Observed.ops _ (by simp [locate, Named.Op.lower]) rfl

theorem lift_exact (l : Layout W b v m n) (r : Ready b C Y h i s)
    (a : Bounds w C Y h) (wide : 3*(w+2) ≤ W.width) :
    ∃ z, ExactRun W liftText s z (2+Pass.ticks n) (rowWrites b m n i) ∧
      RowAt z b.work (lifted h (Y i)) ∧ Observed liftText s (liftLog b Y h i) := by
  obtain ⟨t, setPtr, ptr⟩ := locate_exact 234 217 233 211 (by decide) i l.rows l.shift.len
    (address_word l.count) r.input.args.rows r.idx r.input.args.cols
  have first := setPtr.enlarge (row_low (by decide) b m n i)
  have rt := r.keep l first.frame
  have regs : Pass.Pointers .liftRow (b.rows+i.val*n) b.shift b.work t :=
    ⟨rt.regs.one, ptr, rt.input.args.shift, rt.regs.work⟩
  have enough : w+2 ≤ (W.env 0).width := by simp only [Window.env]; omega
  obtain ⟨z, loop, row, obs⟩ := Pass.exact_run .liftRow (l.lift i) regs rt.input.args.cols
    (rt.input.rows i) rt.input.shift (a.rows i) a.shift enough
  have sub : Pass.writes b.work n ⊆ rowWrites b m n i :=
    Finset.union_subset_union (by decide) Finset.subset_union_left
  exact ⟨z, first.seq (loop.enlarge sub), row,
    (locate_log 234 217 233 211 s).seq setPtr rfl obs⟩

/-- The MatVec arguments are established by the preceding load/add/store
loop and the dynamic output pointer calculation. -/
theorem image_exact (l : Layout W b v m n) (r : Ready b C Y h i s)
    (row : RowAt s b.work (lifted h (Y i))) (a : Bounds w C Y h) (wide : 3*(w+2) ≤ W.width) :
    ∃ z, ExactRun W imageText s z (2+MatVec.ticks m n) (rowWrites b m n i) ∧
      z 214 = ((b.out+i.val*m : ℕ) : ℤ) ∧ RowAt z (b.out+i.val*m) (C.image (lifted h (Y i))) ∧
      Observed imageText s (imageLog b C Y h i) := by
  obtain ⟨t, setPtr, ptr⟩ := locate_exact 214 219 233 210 (by decide) i l.out l.second.len
    (address_word l.count) r.input.args.out r.idx r.input.args.num
  have first := setPtr.enlarge (row_low (by decide) b m n i)
  have rt := r.keep l first.frame
  have args : MatVec.Args b.matrix b.work (b.out+i.val*m) m n (t 215) true t :=
    ⟨rt.input.args.num, rt.input.args.cols, rt.input.args.matrix, rt.regs.work, ptr, rfl, rt.regs.flag⟩
  have vec : RowAt t b.work (lifted h (Y i)) :=
    fun j => (setPtr.frame _ (by have := (l.work.slot j).1; simp; omega)).trans (row j)
  have data : MatVec.Inputs b.matrix b.work (w+2) (Matrix.of C.matrix) (lifted h (Y i)) t :=
    ⟨rt.input.matrix, vec, a.mat, a.lift i⟩
  obtain ⟨z, image, out, obs⟩ := MatVec.image_exact (l.image i) args data wide
  have sub : MatVec.writes (b.out+i.val*m) m ⊆ rowWrites b m n i :=
    Finset.union_subset_union (by decide) Finset.subset_union_right
  rw [image_eq] at out
  exact ⟨z, first.seq (image.enlarge sub),
    (((l.image i).preserved image.frame).1 214 (by decide) (by decide)).trans ptr,
    out, (locate_log 214 219 233 210 s).seq setPtr rfl obs⟩

#print axioms liftText
#print axioms imageText
#print axioms lift_exact
#print axioms image_exact

end CVPRelease.OtherRows
