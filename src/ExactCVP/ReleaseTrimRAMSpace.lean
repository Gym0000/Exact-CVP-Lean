import ExactCVP.ReleaseTrimRAMBoundary

/-! Exact size of the allowed write region and a family of arbitrarily
large overflowing tables. The size of scratch is independent of the cap. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

/-- The write allowance consists of 34 low cells, u provisional IDs
and precisely the number of checked coefficient words. -/
theorem footprint_card (l : Separated c src dst u n) (f : Fin u → ℤ) :
    (footprint c f dst n).card = 34 + u + (selected c f).length*n := by
  let len := (selected c f).length*n
  have le : len ≤ u*n := Nat.mul_le_mul_right n (selected_le ..)
  have low : ∀ i ∈ regs ∪ copyRegs, i ≤ 256 := by
    intro i hi
    rw [Finset.mem_union, mem_regs, mem_copyRegs] at hi
    omega
  have d1 : Disjoint (regs ∪ copyRegs) (rg c.ids u) := by
    apply Finset.disjoint_left.mpr
    intro i hi mem
    have := low i hi
    have := l.idsHigh
    rw [mem_rg] at mem
    omega
  have d2 : Disjoint (regs ∪ copyRegs ∪ rg c.ids u) (rg dst len) := by
    apply Finset.disjoint_left.mpr
    intro i hi mem
    rw [mem_rg] at mem
    rcases Finset.mem_union.mp hi with small | id
    · have := low i small
      have := l.dstHigh
      omega
    · exact Finset.disjoint_left.mp l.idsOut id (mem_rg.mpr (by omega))
  have eq : footprint c f dst n = regs ∪ copyRegs ∪ rg c.ids u ∪ rg dst len := by
    unfold footprint writes indexWrites gatherWrites
    rw [← Finset.union_assoc, Finset.union_right_comm regs]
  rw [eq, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    show (regs ∪ copyRegs).card = 34 by decide]
  simp [rg, len]

theorem footprint_bound (l : Separated c src dst u n) (f : Fin u → ℤ) :
    (footprint c f dst n).card ≤ 34 + u*(n+1) := by
  have := Nat.mul_le_mul_right n (selected_le c f)
  rw [footprint_card l, Nat.mul_succ]
  omega

/-- At zero margin every copy of a constant score must pass the scan. -/
theorem all_ties (c : Params) (f : Fin u → ℤ) (tie : ∀ i j, f i = f j) (zero : c.b = 0) :
    survivors c f = List.finRange u := by
  rw [survivors_eq]
  apply List.filter_eq_self.mpr
  intro i _
  have low := minimum_eq i (fun j => (tie i j).le)
  simp [accept, low, Params.rhs, zero]

/-- For every table size above the budget, all u occurrence IDs are first
written. The return count is zero and the payload area is not touched. -/
theorem huge_overflow (l : TableLayout W c src dst u n w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) (values : FitsTable w Z) (tie : ∀ i j, f i = f j) (zero : c.b = 0)
    (huge : 2^c.exp < u) :
    Runs W trimText s (ticks c f n) (footprint c f dst n) (fun y =>
      y 41 = 0 ∧ y 46 = (u : ℤ) - ((2^c.exp : ℕ) : ℤ) ∧ readRows n y = [] ∧
      (∀ i : Fin u, y (c.ids+i.val) = (i.val : ℤ)) ∧
      ∀ i < u*n, y (dst+i) = s (dst+i)) := by
  have raw := all_ties c f tie zero
  have eq := overflow (c := c) (f := f) (by rw [raw, List.length_finRange]; exact huge)
  apply (no_payload l h fit rows values (.inl eq)).result
  rintro y _ ⟨out, frame⟩
  refine ⟨by simp [out.index.count, eq], by rw [out.index.diff, raw, List.length_finRange],
    by simp [out.rows, eq], ?_, frame⟩
  intro i
  have ids := out.index.raw
  rw [raw] at ids
  simpa using ids i.val (by simp)

#print axioms huge_overflow
#print axioms footprint_card
end CVPRelease.TrimRAM
