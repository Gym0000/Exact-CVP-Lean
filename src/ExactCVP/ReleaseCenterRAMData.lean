import ExactCVP.ReleaseCenterRAMText

/-!
# Resident inputs and descending evaluation

The processed columns at counter i are exactly the suffix [i,n).
The two arrays may overlap if the supplied words agree. For n = 0
the vector pointer is never read and need not point inside the window.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

/-- Address of the numerator. The denominator is one word later. -/
def slot (row j : ℕ) := row + (j+1 + (j+1))

structure Resident (m : Memory) (row vec : ℕ) (a : ℚ)
    (f : Fin n → ℚ) (x : Fin n → ℤ) : Prop where
  count : m 248 = (n : ℤ)
  base : m 249 = (row : ℤ)
  coords : m 250 = (vec : ℤ)
  num : m row = a.num
  den : m (row+1) = (a.den : ℤ)
  nums : ∀ j, m (slot row j.val) = (f j).num
  dens : ∀ j, m (slot row j.val + 1) = ((f j).den : ℤ)
  entry : ∀ j, m (vec + j.val) = x j

/-- Memory requirements concern only the two read-only inputs and the fixed bank. -/
structure Bounds (W : Window) (row vec : ℕ) (a : ℚ) (f : Fin n → ℚ)
    (x : Fin n → ℤ) (H Y : ℕ) : Prop where
  offset : Spine.Fits H a
  fields : ∀ j, Spine.Fits H (f j)
  integers : ∀ j, (x j).natAbs.size ≤ Y
  high : 256 < row
  endRow : row + 2 + 2*n ≤ W.hi
  vector : 0 < n → 256 < vec ∧ vec + n ≤ W.hi
  wide : width n H Y ≤ W.width

theorem scan_subset : scanWrites ⊆ writes := Finset.subset_union_left
theorem scan_control : ctl ∈ scanWrites := by decide

theorem protected_cells (fr : SameOutside writes m u) (j : ℕ)
    (ok : j < 20 ∨ 41 ≤ j ∧ j ≠ 222 ∧ j ≠ 223 ∧ j ≠ 256) : u j = m j :=
  fr j (by rw [mem_writes]; omega)

theorem Resident.frame (h : Resident m row vec a f x) (b : Bounds W row vec a f x H Y)
    (fr : SameOutside writes m u) : Resident u row vec a f x := by
  have keep (j : ℕ) (hj : 256 < j) := protected_cells fr j (by omega)
  have high := b.high
  refine ⟨(protected_cells fr 248 (by decide)).trans h.count,
    (protected_cells fr 249 (by decide)).trans h.base,
    (protected_cells fr 250 (by decide)).trans h.coords,
    (keep _ high).trans h.num, (keep _ (by omega)).trans h.den,
    fun j => (keep _ (by unfold slot; omega)).trans (h.nums j),
    fun j => (keep _ (by unfold slot; omega)).trans (h.dens j), fun j => ?_⟩
  have := (b.vector (Nat.zero_lt_of_lt j.isLt)).1
  exact (keep _ (by omega)).trans (h.entry j)

theorem Resident.scan (h : Resident m row vec a f x) (b : Bounds W row vec a f x H Y)
    (fr : SameOutside scanWrites m u) : Resident u row vec a f x :=
  h.frame b (fr.mono scan_subset)

def doneSet (n i : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => i ≤ j.val

theorem doneSet_end (n : ℕ) : doneSet n n = ∅ := by
  ext j
  simp [doneSet, j.isLt]

theorem doneSet_zero (n : ℕ) : doneSet n 0 = Finset.univ := by simp [doneSet]

theorem doneSet_step (j : Fin n) : doneSet n j.val = insert j (doneSet n (j.val+1)) := by
  ext l
  simp only [doneSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem fresh (j : Fin n) : j ∉ doneSet n (j.val+1) := by simp [doneSet]

def prodAt (a : ℚ) (f : Fin n → ℚ) (i : ℕ) : ℕ :=
  a.den * ∏ j ∈ doneSet n i, (f j).den

def sumAt (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ doneSet n i, x j * clear (dotDen a f) (f j)

theorem prod_start : prodAt a f n = a.den := by simp [prodAt, doneSet_end]
theorem prod_end : prodAt a f 0 = dotDen a f := by rw [prodAt, doneSet_zero, dotDen_eq]
theorem sum_start : sumAt a f x n = 0 := by simp [sumAt, doneSet_end]
theorem sum_end : clear (dotDen a f) a - sumAt a f x 0 = dotNum (dotDen a f) a f x := by
  rw [sumAt, doneSet_zero, dotNum_eq]

theorem prod_step (j : Fin n) :
    prodAt a f j.val = prodAt a f (j.val+1) * (f j).den := by
  unfold prodAt
  rw [doneSet_step j, Finset.prod_insert (fresh j), mul_left_comm, mul_comm]

theorem sum_step (j : Fin n) :
    sumAt a f x j.val = x j * clear (dotDen a f) (f j) + sumAt a f x (j.val+1) := by
  unfold sumAt
  rw [doneSet_step j, Finset.sum_insert (fresh j)]

theorem prod_dvd : prodAt a f i ∣ dotDen a f := by
  rw [prodAt, dotDen_eq]
  exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))

theorem width_pos : 1 ≤ width n H Y := by unfold width dotGrowth; omega

namespace Bounds

variable (b : Bounds W row vec a f x H Y)
include b

theorem room : 256 < W.hi := by have := b.high; have := b.endRow; omega
theorem len : n ≤ W.hi := by have := b.endRow; omega
theorem addr (j : Fin n) : slot row j.val + 1 < W.hi := by
  have := b.endRow
  unfold slot
  omega

theorem dot : DotBounds a f x H Y := dot_bounds b.offset b.fields b.integers

theorem word : width n H Y ≤ (W.env 0).width := by
  have := b.wide
  unfold Window.env
  dsimp
  omega

theorem fieldWord : H ≤ (W.env 0).width := by
  apply le_trans _ b.word
  unfold width dotGrowth
  omega

theorem prodWord (i : ℕ) : bits (prodAt a f i : ℤ) ≤ (W.env 0).width := by
  have le := Nat.le_of_dvd (dotDen_pos a f) (prod_dvd (i := i))
  apply (Nat.size_le_size le).trans
  apply b.dot.denominator.trans
  apply le_trans _ b.word
  unfold width dotGrowth
  omega

theorem denWord : bits (dotDen a f : ℤ) ≤ (W.env 0).width := prod_end ▸ b.prodWord 0

theorem divWord (q : ℚ) : bits ((dotDen a f : ℤ) / (q.den : ℤ)) ≤ (W.env 0).width :=
  (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans b.denWord

theorem clearWord {q : ℚ} (hq : Spine.Fits H q) :
    bits (clear (dotDen a f) q) ≤ (W.env 0).width := by
  apply (clear_size b.dot.denominator hq).trans
  apply le_trans _ b.word
  unfold width dotGrowth
  omega

theorem intWord (j : Fin n) : bits (x j) ≤ (W.env 0).width := by
  apply (b.integers j).trans
  apply le_trans _ b.word
  exact Nat.le_add_right ..

theorem termWord (j : Fin n) :
    bits (x j * clear (dotDen a f) (f j)) ≤ (W.env 0).width := by
  apply (b.dot.term j).trans
  apply le_trans _ b.word
  unfold width dotGrowth
  omega

theorem sumWord (i : ℕ) : bits (sumAt a f x i) ≤ (W.env 0).width := by
  apply (b.dot.accumulator (doneSet n i)).trans
  apply le_trans _ b.word
  have hc := (Finset.card_le_univ (doneSet n i)).trans_eq (Fintype.card_fin n)
  unfold width dotGrowth
  omega

end Bounds

end CVPRelease.CenterRAM

