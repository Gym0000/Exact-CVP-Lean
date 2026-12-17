import ExactCVP.ReleaseEndLeafResources

/-! # Satisfiable, contiguous caller layouts with arbitrary old data

The witnesses in this file show that the entry contract can be met.
No loading operation in this file is part of the leaf or its charges.
-/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

variable {d r D k : ℕ}

def packed (c : Prepared d r D k) := PickRow.packed (15*d+r) k c.xs.length
def matrixBase (c : Prepared d r D k) := (packed c).src + c.leaf.length
def destBase (c : Prepared d r D k) := matrixBase c + (15*d+r)*(15*d+r)

theorem packed_layout (c : Prepared d r D k) :
    Layout c (packed c) (matrixBase c) (destBase c) := by
  refine ⟨PickRow.packed_separate c.leaf, ?_,?_,?_,?_,?_⟩
  · constructor
    all_goals simp only [packed,destBase,matrixBase,PickRow.packed,
      show c.leaf.xs = c.xs from rfl]
    all_goals first | omega | (apply apart_disjoint; unfold apart; omega)
  all_goals simp only [packed,destBase,matrixBase,PickRow.packed]
  all_goals first | omega | (apply apart_disjoint; unfold apart; omega)

theorem packed_fresh_layout (q : Request d r D k) :
    FreshLayout q (packed q.base) (matrixBase q.base) (destBase q.base) := by
  refine ⟨packed_layout _,?_,?_,?_,?_,?_⟩
  all_goals
    apply apart_disjoint
    simp only [apart,packed,matrixBase,PickRow.packed,q.length,show q.base.xs = q.xs from rfl]
    omega

private theorem store_list (m : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ v, WordsAt v base xs ∧ SameOutside (rg base xs.length) m v := by
  induction xs generalizing base with
  | nil => exact ⟨m,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨u,rest,frame⟩ := ih (base+1)
    refine ⟨u.update base x,wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro j
      rw [Finsupp.update_apply,ite_eq_right (show base+1+j.val ≠ base by omega)]
      exact rest j
    · intro j hj
      rw [mem_rg,List.length_cons] at hj
      rw [Finsupp.update_apply,ite_eq_right (show j ≠ base by omega)]
      exact frame j (by rw [mem_rg]; omega)

/-- Neither vector, nor the ticket status, reverse cursor or compiler slot
needs to be cleared in order to enter this fragment. -/
structure Dirty (c : Prepared d r D k) (old m : Memory) : Prop where
  index : m 215 = old 215
  flag : m 216 = old 216
  cursor : m 253 = old 253
  control : m 256 = old 256
  tmp : ∀ j : Fin (15*d+r), m ((packed c).vec+j.val) = old ((packed c).vec+j.val)
  high : ∀ j, destBase c ≤ j → m j = old j

theorem packed_input (c : Prepared d r D k) (old : Memory) :
    ∃ m, Input c (packed c) (matrixBase c) (destBase c) m ∧
      TapeRAM.Args m (packed c).src c.reader.count ∧ Dirty c old m := by
  let a := packed c
  let p := matrixBase c
  let dst := destBase c
  let regs := (((old.update 200 a.src).update 201 c.reader.count).update 218 p).update 219 dst
  obtain ⟨v,T,fr⟩ := store_list regs p (zm (Shear.T c.M c.J))
  rw [ShearRAM.matrix_length] at fr
  obtain ⟨m,input,low,vec,high⟩ := PickRow.packed_input c.leaf v
  obtain ⟨arrays,tape⟩ := PickRow.input_iff.mp input
  rw [c.tape_eq] at tape
  have top : 256 < p := (packed_layout c).matrixHigh
  have rows : 258 ≤ a.rows := Nat.le_add_right ..
  have same (i : ℕ) (hi : i ≤ 256) (free : i ∉ PickRow.registers) : m i = regs i := by
    exact (low i (show i < a.rows by omega) free).trans (fr i (by rw [mem_rg]; omega))
  have unchanged (j : ℕ) (hj : 256 < j) (away : j < p ∨ dst ≤ j) : v j = old j := by
    change j < p ∨ p + (15*d+r)*(15*d+r) ≤ j at away
    rw [fr j (by rw [mem_rg]; omega)]
    simp [regs,Finsupp.update_apply,show j ≠ 200 by omega,show j ≠ 201 by omega,
      show j ≠ 218 by omega,show j ≠ 219 by omega]
  have matrix : WordsAt m p (zm (Shear.T c.M c.J)) :=
    fun j => (high (p+j.val) (Nat.le_add_right ..)).trans (T j)
  refine ⟨m,⟨arrays,tape,matrix,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [same 218 (by decide) (by decide)]
    simp [regs,p,Finsupp.update_apply]
  · rw [same 219 (by decide) (by decide)]
    simp [regs,dst]
  · rw [same 200 (by decide) (by decide)]
    simp [regs,a,Finsupp.update_apply]
  · rw [same 201 (by decide) (by decide)]
    simp [regs,Finsupp.update_apply]
  · rw [same 215 (by decide) (by decide)]
    simp [regs,Finsupp.update_apply]
  · rw [same 216 (by decide) (by decide)]
    simp [regs,Finsupp.update_apply]
  · rw [same 253 (by decide) (by decide)]
    simp [regs,Finsupp.update_apply]
  · rw [same 256 (by decide) (by decide)]
    simp [regs,Finsupp.update_apply]
  · intro j
    refine (vec j).trans (unchanged _ ?_ (.inl ?_))
    · exact (packed_layout c).reader.vecHigh.trans_le (Nat.le_add_right ..)
    · simp only [p,matrixBase,packed,PickRow.packed]
      omega
  · intro j hj
    have hp : p ≤ destBase c := Nat.le_add_right ..
    exact (high j (hp.trans hj)).trans (unchanged j (top.trans_le (hp.trans hj)) (.inr hj))

/-- A fresh call can start over arbitrary previous tape words as well. -/
theorem packed_fresh_input (q : Request d r D k) (old : Memory) :
    let a := packed q.base
    ∃ m, FreshInput q a (matrixBase q.base) (destBase q.base) m ∧
      (∀ j : Fin q.reader.count, m (a.src+j.val) = old (a.src+j.val)) ∧
      (∀ j : Fin (15*d+r), m (a.vec+j.val) = old (a.vec+j.val)) ∧
      ∀ j, destBase q.base ≤ j → m j = old j := by
  intro a
  obtain ⟨m,h,args,dirty⟩ := packed_input q.base old
  have b := packed_fresh_layout q
  have input : FreshInput q a (matrixBase q.base) (destBase q.base) m :=
    ⟨args,h.arrays,h.matrix,h.matPtr,h.destPtr⟩
  let tape := fun j : Fin q.reader.count => old (a.src+j.val)
  obtain ⟨u,cells,fr⟩ := store_list m a.src (List.ofFn tape)
  rw [List.length_ofFn] at fr
  refine ⟨u,input.frame b (fr.mono Finset.subset_union_right), Edge.rowAt_iff_words.mpr cells,?_,?_⟩
  · intro j
    have sep : Disjoint (rg a.vec (15*d+r)) (rg a.src q.reader.count) := by
      rw [← q.length]
      exact b.reader.tapeApart
    exact (fr _ (Finset.disjoint_left.mp sep (mem_rg.mpr ⟨by omega,by omega⟩))).trans (dirty.tmp j)
  · intro j hj
    have high : a.src + q.reader.count ≤ destBase q.base := by
      rw [← q.length]
      exact Nat.le_add_right ..
    exact (fr _ (by rw [mem_rg]; omega)).trans (dirty.high j hj)

#print axioms packed
#print axioms matrixBase
#print axioms destBase
#print axioms packed_layout
#print axioms packed_input
#print axioms packed_fresh_layout
#print axioms packed_fresh_input

end CVPRelease.EndLeaf
