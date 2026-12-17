import ExactCVP.ReleaseTabAllocatePrepare

/-!
# Prefix frame and exact size of the write allowance

The two dense tables reserve u rows each. The write allowance includes
only the distinct prefix and the selected prefix, respectively.
-/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {k r : ℕ}

def regs := prepWrites ∪ TabSelect.regs

def footprint (D : Bases) (u l k r : ℕ) :=
  prepWrites ∪ TabSelect.footprint (buffers D u l) u l k r

theorem selector_gap {i : ℕ} (mem : i ∈ TabSelect.regs) : i < 55 ∨ 200 ≤ i := by
  rcases Finset.mem_union.mp mem with early | late
  · simp only [TabSelect.earlyRegs, Finset.mem_union, mem_rg, Finset.mem_insert,
      Finset.mem_singleton] at early
    omega
  · simp only [TabSelect.residentRegs, TabSelect.prepareWrites, TabSelect.countWrites,
      Setup.loopWrites, TabSelect.routeWrites, Finset.mem_union, ScoreRAM.mem_lowWrites,
      TabSelect.marginWrites, TrimRAM.mem_regs, TrimRAM.mem_copyRegs,
      Finset.mem_insert, Finset.mem_singleton] at late
    omega

theorem regs_low {i : ℕ} (mem : i ∈ regs) : i ≤ 256 := by
  rcases Finset.mem_union.mp mem with a | b
  · rw [mem_prepWrites] at a
    omega
  · exact TabSelect.regs_low b

theorem regs_card : regs.card = 62 := by decide +kernel

theorem selector_free (hi : 265 ≤ D.free)
    (fr : SameOutside (TabSelect.footprint (buffers D u l) u l k r) s v) :
    v 113 = s 113 := by
  have miss : 113 ∉ TabSelect.regs := fun h => by have := selector_gap h; omega
  apply fr
  simp only [TabSelect.footprint_eq, Finset.mem_union, miss, false_or,
    DistinctRows.mem_workspace, buffers, output, dense, mem_rg]
  omega

theorem footprint_eq (D : Bases) (l r : ℕ) (hk : k ≤ u) :
    footprint D u l k r =
      regs ∪ rg D.free (3*u) ∪ rg (dense D.free u) (k*l) ∪ rg (output D.free u l) (r*l) := by
  rw [footprint, TabSelect.footprint_eq]
  ext i
  simp only [regs, buffers, Finset.mem_union, DistinctRows.mem_workspace, mem_rg]
  by_cases pre : i ∈ prepWrites <;> by_cases low : i ∈ TabSelect.regs <;>
    simp only [pre, low, true_or, false_or]
  omega

theorem footprint_card (hi : 265 ≤ D.free) (hk : k ≤ u) (l r : ℕ) :
    (footprint D u l k r).card = 62 + 3*u + k*l + r*l := by
  have len := Nat.mul_le_mul_right l hk
  rw [footprint_eq D l r hk, TabSelect.card_append, TabSelect.card_append,
    TabSelect.card_append, regs_card]
  · intro i h
    have := regs_low h
    omega
  · intro i h
    unfold dense
    rcases Finset.mem_union.mp h with low | buf
    · have := regs_low low
      omega
    · rw [mem_rg] at buf
      omega
  · intro i h
    unfold output dense
    simp only [Finset.mem_union, mem_rg, dense] at h
    rcases h with (low | buf) | buf
    · have := regs_low low
      omega
    · omega
    · omega

theorem footprint_bound (hi : 265 ≤ D.free) (hk : k ≤ u) (hr : r ≤ u) (l : ℕ) :
    (footprint D u l k r).card ≤ 62 + capacity u l := by
  rw [footprint_card hi hk, capacity, Nat.mul_add, Nat.mul_left_comm u 2, Nat.mul_comm u 3]
  have := Nat.mul_le_mul_right l hk
  have := Nat.mul_le_mul_right l hr
  omega

theorem location (hk : k ≤ u) (hr : r ≤ u)
    {i : ℕ} (mem : i ∈ footprint D u l k r) :
    i ∈ regs ∨ D.free ≤ i ∧ i < top D.free u l := by
  have := Nat.mul_le_mul_right l hk
  have := Nat.mul_le_mul_right l hr
  rw [footprint_eq D l r hk] at mem
  simp only [Finset.mem_union, mem_rg, output, dense] at mem
  unfold top output dense
  rcases mem with ((low | buf) | buf) | buf
  · exact .inl low
  all_goals exact .inr (by omega)

/-- Covers the outer controller, all earlier high memory, all later high
memory and the unused tails inside this allocation. -/
structure Preserved (F u l k r : ℕ) (s v : Memory) : Prop where
  bank : ∀ i, 55 ≤ i → i < 200 → i ≠ 113 → v i = s i
  durable : ∀ i, 140 ≤ i → i ≤ 199 → v i = s i
  before : ∀ i, 256 < i → i < F → v i = s i
  after : ∀ i, top F u l ≤ i → v i = s i
  denseTail : ∀ i, k*l ≤ i → i < u*l → v (dense F u+i) = s (dense F u+i)
  outputTail : ∀ i, r*l ≤ i → i < u*l → v (output F u l+i) = s (output F u l+i)

theorem preserved (hi : 265 ≤ D.free) (hk : k ≤ u) (hr : r ≤ u)
    (fr : SameOutside (footprint D u l k r) s v) : Preserved D.free u l k r s v := by
  have bank (i : ℕ) (lo : 55 ≤ i) (up : i < 200) (ne : i ≠ 113) : v i = s i := by
    apply fr
    intro mem
    have low := (location hk hr mem).resolve_right (by omega)
    rcases Finset.mem_union.mp low with pre | sel
    · rw [mem_prepWrites] at pre
      omega
    · have := selector_gap sel
      omega
  have miss (i : ℕ) (high : 256 < i) : i ∉ regs := fun h => high.not_ge (regs_low h)
  refine ⟨bank, fun i lo up => bank i (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · intro i lo up
    exact fr _ fun h => up.not_ge ((location hk hr h).resolve_left (miss i lo)).1
  · intro i lo
    have bound := lo
    rw [top_eq] at bound
    exact fr _ fun h => lo.not_gt ((location hk hr h).resolve_left (miss i (by omega))).2
  all_goals
    intro i lo up
    apply fr
    rw [footprint_eq D l r hk]
    simp only [Finset.mem_union, mem_rg, output, dense]
    rw [or_iff_right (miss _ (by omega))]
    have := Nat.mul_le_mul_right l hk
    omega

theorem saved_ids (hi : 265 ≤ D.free) (hk : k ≤ u)
    (fr : SameOutside (TabSelect.residentWrites (buffers D u l) k l r) s v) (a : Fin k) :
    v ((buffers D u l).rows.ids+a.val) = s ((buffers D u l).rows.ids+a.val) := by
  have miss : D.free+u+u+a.val ∉ TabSelect.residentRegs := fun h => by
    have := TabSelect.resident_low h
    omega
  apply fr
  simp only [TabSelect.resident_writes_eq, buffers, Finset.mem_union, miss, false_or, mem_rg,
    output, dense]
  omega

#print axioms regs_card
#print axioms footprint_card
#print axioms footprint_bound
#print axioms selector_free
#print axioms preserved
#print axioms saved_ids

end CVPRelease.TabAllocate
