import ExactCVP.ReleaseMatVecDot

/-! # The dynamic calling convention and memory separation -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

variable {W : Window} {s u : Memory} {p q r m n w : ℕ} {a : ℤ}
  {D : Mat m n} {x : Vec n} {b ok : Bool}

/-- The two input ranges may alias one another. All three bases and
exclusive ends fit the same caller window. -/
structure Layout (W : Window) (p q r m n : ℕ) : Prop where
  matrixHigh : 256 < p
  vectorHigh : 256 < q
  outputHigh : 256 < r
  matrixEnd : p + m*n ≤ W.hi
  vectorEnd : q + n ≤ W.hi
  outputEnd : r + m ≤ W.hi
  matrixFree : Disjoint (rg p (m*n)) (rg r m)
  vectorFree : Disjoint (rg q n) (rg r m)

/-- Entry memory. Neither working cells nor destination contents occur here. -/
structure Args (p q r m n : ℕ) (a : ℤ) (ok : Bool) (s : Memory) : Prop where
  rows : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (p : ℤ)
  vector : s 213 = (q : ℤ)
  dest : s 214 = (r : ℤ)
  factor : s 215 = a
  flag : s 216 = if ok then 1 else 0

def scratch : Finset ℕ := insert 200 (insert 202 controlWrites)
def writes (r m : ℕ) : Finset ℕ := scratch ∪ rg r m
def loopWrites (r m : ℕ) : Finset ℕ := controlWrites ∪ rg r m

theorem mem_scratch {j : ℕ} :
    j ∈ scratch ↔ j = 200 ∨ j = 202 ∨ (20 ≤ j ∧ j < 30) ∨ j = 256 := by
  simp only [scratch, Finset.mem_insert, mem_controlWrites]

theorem mem_writes {j : ℕ} : j ∈ writes r m ↔
    (j = 200 ∨ j = 202 ∨ (20 ≤ j ∧ j < 30) ∨ j = 256) ∨ (r ≤ j ∧ j < r+m) := by
  simp only [writes, Finset.mem_union, mem_scratch, mem_rg]

theorem writes_card (hr : 256 < r) : (writes r m).card = m + 13 := by
  have sep : Disjoint scratch (rg r m) := by
    apply Finset.disjoint_left.mpr
    intro k ha hb
    rw [mem_scratch] at ha
    rw [mem_rg] at hb
    omega
  rw [writes, Finset.card_union_of_disjoint sep, show scratch.card = 13 by decide]
  simp [rg, Nat.add_comm]

theorem loop_sub (r m : ℕ) : loopWrites r m ⊆ writes r m := by
  intro j hj
  rw [loopWrites, Finset.mem_union, mem_controlWrites, mem_rg] at hj
  rw [mem_writes]
  omega

theorem slot_sub (r : ℕ) (i : Fin m) : cellWrites (r+i.val) ⊆ loopWrites r m :=
  Finset.insert_subset (Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩))
    Finset.subset_union_left

namespace Layout

variable (h : Layout W p q r m n)
include h

theorem room : 256 < W.hi := h.outputHigh.trans_le ((Nat.le_add_right ..).trans h.outputEnd)
theorem rows : m ≤ W.hi := (Nat.le_add_left ..).trans h.outputEnd
theorem cols : n ≤ W.hi := (Nat.le_add_left ..).trans h.vectorEnd
theorem slot (i : Fin m) : 256 < r+i.val ∧ r+i.val < W.hi :=
  ⟨h.outputHigh.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left i.isLt _).trans_le h.outputEnd⟩

theorem row (i : Fin m) : RowLayout W (p+i.val*n) q n := by
  refine ⟨h.matrixHigh.trans_le (Nat.le_add_right ..), h.vectorHigh, ?_, h.vectorEnd⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (row_end i n) _).trans h.matrixEnd

theorem empty : Layout W p q r m 0 := by
  have hp := h.matrixEnd
  have hq := h.vectorEnd
  refine ⟨h.matrixHigh, h.vectorHigh, h.outputHigh, by omega, by omega, h.outputEnd, ?_, ?_⟩ <;>
    simp [rg]

theorem width (hw : 3*w ≤ W.width) : outWidth w n + 1 ≤ (W.env 0).width := by
  have hn : n.size ≤ addressBits W.hi := Nat.size_le_size h.cols
  simp only [outWidth, Window.env, Nat.max_zero]
  omega

/-- A physical frame for descriptors 210–255 and *all* input cells, including
arbitrary stale guest data. This statement also applies to intermediate states. -/
theorem preserved (fr : SameOutside (writes r m) s u) :
    (∀ j, 210 ≤ j → j ≤ 255 → u j = s j) ∧
    (∀ j ∈ rg p (m*n), u j = s j) ∧ (∀ j ∈ rg q n, u j = s j) := by
  have ho := h.outputHigh
  refine ⟨fun j lo hi => fr _ (by rw [mem_writes]; omega), ?_, ?_⟩
  · intro j hj
    have hp := h.matrixHigh
    have free := Finset.disjoint_left.mp h.matrixFree hj
    rw [mem_rg] at hj free
    exact fr _ (by rw [mem_writes]; omega)
  · intro j hj
    have hq := h.vectorHigh
    have free := Finset.disjoint_left.mp h.vectorFree hj
    rw [mem_rg] at hj free
    exact fr _ (by rw [mem_writes]; omega)

theorem sources (hd : TableAt s p D) (hx : RowAt s q x)
    (fr : SameOutside (writes r m) s u) : TableAt u p D ∧ RowAt u q x := by
  obtain ⟨_, left, right⟩ := h.preserved fr
  exact ⟨fun i j => (left _ (row_mem p i j)).trans (hd i j),
    fun j => (right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)).trans (hx j)⟩

end Layout

/-- Read-only state after installing the effective dimension and scalar. -/
structure Ready (p q r : ℕ) (a : ℤ) (D : Mat m n) (x : Vec n) (s : Memory) : Prop where
  matrix : s 212 = (p : ℤ)
  vector : s 28 = (q : ℤ)
  dest : s 214 = (r : ℤ)
  cols : s 202 = (n : ℤ)
  factor : s 200 = a
  data : TableAt s p D
  reply : RowAt s q x

/-- The loop body restores register 28 by leaving it untouched. -/
def rowScratch : Finset ℕ := controlWrites \ {28}

theorem rowScratch_sub : rowScratch ⊆ controlWrites := Finset.sdiff_subset

theorem Ready.keep (h : Ready p q r a D x s) (lay : Layout W p q r m n)
    (fr : SameOutside (loopWrites r m) s u) (vec : u 28 = s 28) :
    Ready p q r a D x u := by
  have hr := lay.outputHigh
  have fix (j : ℕ) (lo : 200 ≤ j) (hi : j ≤ 255) := fr j (by
    rw [loopWrites, Finset.mem_union, mem_controlWrites, mem_rg]
    omega)
  obtain ⟨hd, hx⟩ := lay.sources h.data h.reply (fr.mono (loop_sub r m))
  exact ⟨(fix 212 (by decide) (by decide)).trans h.matrix, vec.trans h.vector,
    (fix 214 (by decide) (by decide)).trans h.dest,
    (fix 202 (by decide) (by decide)).trans h.cols,
    (fix 200 (by decide) (by decide)).trans h.factor, hd, hx⟩

#print axioms Layout.preserved
#print axioms writes

end CVPRelease.MatVec
