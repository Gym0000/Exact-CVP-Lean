import ExactCVP.ReleaseGramRAMCursor

/-! # In-place residual tables and disjoint columns -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)

variable {W : Window} {s u : Mem} {p q r m n w k : ℕ} {v : Column m}
  {X Y : Data m n} {d e : ℤ}

def projections (d e : ℤ) (v : Column m) (X Y : Data m n) : Data m n :=
  fun i => project d e v (X i) (Y i)

def partialTable (d e : ℤ) (v : Column m) (X Y : Data m n) (k : ℕ) : Data m n :=
  fun i => if k ≤ i.val then projections d e v X Y i else Y i

theorem partial_start (d e : ℤ) (v : Column m) (X Y : Data m n) :
    partialTable d e v X Y n = Y := by
  funext i
  exact ite_eq_right (Nat.not_le_of_gt i.isLt)

theorem partial_done (d e : ℤ) (v : Column m) (X Y : Data m n) :
    partialTable d e v X Y 0 = projections d e v X Y := by
  funext i
  exact ite_eq_left (Nat.zero_le _)

structure Resident (p q r : ℕ) (d e : ℤ) (v : Column m) (X Y : Data m n) (s : Mem) : Prop where
  dim : s 210 = (m : ℤ)
  pivot : s 211 = (p : ℤ)
  denom : s 214 = d
  scale : s 215 = e
  count : s 216 = (n : ℤ)
  vs : RowAt s p v
  xs : TableAt s q X
  ys : TableAt s r Y

structure BatchInput (p q r : ℕ) (d e : ℤ) (v : Column m) (X Y : Data m n) (s : Mem) : Prop
    extends Resident p q r d e v X Y s where
  original : s 212 = (q : ℤ)
  residual : s 213 = (r : ℤ)

theorem Resident.replace {Z : Data m n} (h : Resident p q r d e v X Y s)
    (lay : BatchLayout W p q r m n) (fr : SameOutside (batchWrites r m n) s u)
    (put : TableAt u r Z) : Resident p q r d e v X Z u := by
  have hp := lay.pLow
  have hq := lay.qLow
  refine ⟨(fr 210 (lay.reg _ le_rfl (by decide) (by decide) (by decide))).trans h.dim,
    (fr 211 (lay.reg _ (by decide) (by decide) (by decide) (by decide))).trans h.pivot,
    (fr 214 (lay.reg _ (by decide) (by decide) (by decide) (by decide))).trans h.denom,
    (fr 215 (lay.reg _ (by decide) (by decide) (by decide) (by decide))).trans h.scale,
    (fr 216 (lay.reg _ (by decide) (by decide) (by decide) (by decide))).trans h.count,
    ?_, ?_, put⟩
  · intro i
    have away := Finset.disjoint_left.mp lay.pivotFree
      (show p+i.val ∈ rg p m from mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
    rw [mem_rg] at away
    exact (fr _ (by rw [mem_batchWrites]; omega)).trans (h.vs i)
  · intro i j
    have away := Finset.disjoint_left.mp lay.originalsFree (Edge.row_mem q i j)
    rw [mem_rg] at away
    exact (fr _ (by rw [mem_batchWrites]; omega)).trans (h.xs i j)

theorem Resident.keep (h : Resident p q r d e v X Y s)
    (lay : BatchLayout W p q r m n) (fr : SameOutside batchLocal s u) :
    Resident p q r d e v X Y u := by
  have := lay.rLow
  exact h.replace lay (fr.mono Finset.subset_union_left)
    (fun i j => (fr _ (by rw [mem_batchLocal]; omega)).trans (h.ys i j))

theorem col_before {i j : Fin n} (h : i.val < j.val) (a : Fin m) :
    i.val*m + a.val < j.val*m := by
  have le := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at le
  omega

theorem other_column (hr : 257 < r) {i j : Fin n} (hne : j ≠ i) (a : Fin m) :
    r+j.val*m+a.val ∉ projectWrites (r+i.val*m) m := by
  rw [mem_projectWrites]
  have ne : j.val ≠ i.val := fun eq => hne (Fin.ext eq)
  rcases lt_or_gt_of_ne ne with lt | gt
  · have := col_before lt a
    omega
  · have le := Nat.mul_le_mul_right m gt
    rw [Nat.succ_mul] at le
    omega

theorem one_column (hr : 257 < r) (i : Fin n)
    (old : TableAt s r (partialTable d e v X Y (i.val+1)))
    (fr : SameOutside (projectWrites (r+i.val*m) m) s u)
    (put : RowAt u (r+i.val*m) (project d e v (X i) (Y i))) :
    TableAt u r (partialTable d e v X Y i.val) := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa [partialTable, projections] using put
  · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
    intro a
    rw [fr _ (other_column hr eq a), old j a]
    simp only [partialTable, show i.val+1 ≤ j.val ↔ i.val ≤ j.val by omega]

#print axioms one_column

end CVPRelease.GramRAM
