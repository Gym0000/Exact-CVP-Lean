import ExactCVP.ReleaseOtherRowsRow

/-! # Forward occurrence order with a descending loop counter -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (keepRow row_sub row_disj)

open Edge (Observed Log)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {k : ℕ}

def setupWrites : Finset ℕ := {231,232,213,216}

theorem setup_exact (l : Layout W b v m n) (d : Args b v m n s) :
    ∃ z, ExactRun W (block setup) s z 4 setupWrites ∧ Installed b z ∧ z 232 = (v : ℤ) := by
  have room := l.work.room
  have wv : addressBits v ≤ (W.env 0).width := address_word l.count
  have wp : addressBits b.work ≤ (W.env 0).width := address_word l.work.base
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W setup s := by
    simp [setup, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, d.count, d.work, wv, wp, w1]
    omega
  have wr : writesIn setupWrites setup s := by
    simp [setup, writesIn, Named.Op.lower, writeAddress, setupWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨?_,?_,?_⟩, ?_⟩ <;>
    simp [setup, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, d.count, d.work]

theorem advance_exact (j : Fin v) (l : Layout W b v m n) (d : Args b v m n s)
    (one : s 231 = 1) (left : s 232 = ((j.val+1 : ℕ) : ℤ)) :
    ∃ z, ExactRun W (block advance) s z 2 {232,233} ∧
      z 232 = (j.val : ℤ) ∧ z 233 = (j.rev.val : ℤ) := by
  have room := l.work.room
  have wv : addressBits v ≤ (W.env 0).width := address_word l.count
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : bits ((j.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (j.isLt.trans_le l.count)
  have safe : safeBlock W advance s := by
    simp [advance, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, d.count, one, left, wv, w1, wk]
    omega
  have wr : writesIn {232,233} advance s := by
    simp [advance, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [advance, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, d.count, one, left, Fin.rev]

/-- The initialized prefix is indexed by occurrences, with no condition
on equality of the rows at two different indices. -/
structure Filling (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ)
    (k : ℕ) (s : Memory) : Prop where
  input : Entry b C Y h s
  regs : Installed b s
  left : s 232 = (k : ℤ)
  done : ∀ i : Fin v, i.val < v-k → RowAt s (b.out+i.val*m) (C.V' h (Y i))

theorem low_sub {F : Finset ℕ} (low : F ⊆ scratch) (b : Bases) (v m n : ℕ) :
    F ⊆ writes b v m n := low.trans Finset.subset_union_left

theorem Filling.stable (u : Filling b C Y h k s) (l : Layout W b v m n) :
    Filling b C Y h k (s.update ctl 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) s).update (a := ctl) (by decide) 1
  exact ⟨u.input.keep l (fr.mono (low_sub (by decide) ..)),
    ⟨(fr _ (by decide)).trans u.regs.one, (fr _ (by decide)).trans u.regs.work,
      (fr _ (by decide)).trans u.regs.flag⟩, (fr _ (by decide)).trans u.left,
    fun i hi j => (fr _ (by have := ((l.out.row i).slot j).1; simp; omega)).trans (u.done i hi j)⟩

theorem earlier {i j : Fin v} (l : Layout W b v m n) (ne : i ≠ j) :
    Disjoint (rg (b.out+i.val*m) m) (rowWrites b m n j) := by
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr ?_,
    Finset.disjoint_union_right.mpr ⟨l.separate.symm.mono_left (row_sub _ _ i), row_disj _ _ ne⟩⟩
  intro p hp e
  have := (l.out.row i).above hp
  rw [mem_rowTemps] at e
  omega

def stepLog (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ)
    (j : Fin v) : Log := [none, none] ++ rowLog b C Y h j.rev

theorem step_length (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (j : Fin v) : (stepLog b C Y h j).length = 2 + rowTicks m n := by
  rw [stepLog, List.length_append, row_length]
  rfl

theorem Filling.round (j : Fin v) (u : Filling b C Y h (j.val+1) s)
    (l : Layout W b v m n) (a : Bounds w C Y h) (wide : 3*(w+2) ≤ W.width) :
    (∃ z, ExactRun W (.seq (block advance) rowText) s z (2+rowTicks m n) (writes b v m n) ∧
      Filling b C Y h j.val z) ∧
    Observed (.seq (block advance) rowText) s (stepLog b C Y h j) := by
  obtain ⟨t, adv, cnt, idx⟩ := advance_exact j l u.input.args u.regs.one u.left
  have first := adv.enlarge (low_sub (by decide) b v m n)
  have ready : Ready b C Y h j.rev t :=
    ⟨u.input.keep l first.frame,
      ⟨(adv.frame _ (by decide)).trans u.regs.one, (adv.frame _ (by decide)).trans u.regs.work,
       (adv.frame _ (by decide)).trans u.regs.flag⟩, idx⟩
  obtain ⟨z, path, out, obs⟩ := row_exact l ready a wide
  have after := ready.keep l path.frame
  have advLog : Observed (block advance) s [none, none] :=
    Observed.ops _ (by simp [advance, Named.Op.lower]) rfl
  refine ⟨⟨z, first.seq (path.enlarge (row_sub_writes ..)), after.input, after.regs,
    (path.frame 232 (l.row_fixed _ (by decide) (by decide))).trans cnt, ?_⟩,
    advLog.seq adv rfl obs⟩
  intro i hi
  by_cases eq : i = j.rev
  · subst i
    exact out
  · have ne : i.val ≠ v-(j.val+1) := fun e => eq (Fin.ext (by simpa [Fin.rev] using e))
    have old : RowAt t (b.out+i.val*m) (C.V' h (Y i)) := fun c =>
      (adv.frame _ (by have := ((l.out.row i).slot c).1; simp; omega)).trans (u.done i (by omega) c)
    exact keepRow old (earlier l eq) path.frame

#print axioms setup
#print axioms advance
#print axioms setup_exact
#print axioms Filling.round

end CVPRelease.OtherRows
