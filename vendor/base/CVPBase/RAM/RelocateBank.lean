/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.RelocateSpill

/-!
# Restoring the length and freeing the input registers

Dividing the final spill address by 32 recovers the length. The empty
input goes directly to the common initialization with a fixed base.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

variable {P : Program} {e w : ℕ} {xs : List Bool} {m : Memory}

/-- The first eight source cells can now be used as scratch registers. -/
structure Bank (xs : List Bool) (m : Memory) : Prop where
  /-- Original input length. -/
  len : m 0 = ↑xs.length
  /-- First destination address. -/
  ptr : m 1 = ↑(base xs.length)
  /-- Already saved tags. -/
  saved : ∀ i, i < 8 → i < xs.length → m (base xs.length + i) = loadBits xs (i + 1)
  /-- Remaining source tags. -/
  source : ∀ i, 8 ≤ i → i < xs.length → m (i + 1) = loadBits xs (i + 1)

/-- Exact number of instructions before the common initialization. -/
def bankSteps (n : ℕ) := if n = 0 then 3 else 25

/-- Recover the length from the pointer without reading an original tag. -/
private theorem restore (h : Placed P e xs.length w) (pos : 0 < xs.length)
    (inv : Spilling xs m 7) :
    ∃ r, Path P (limit xs.length) (rate w) (e + 24) m (e + 27) r 3 ∧ Bank xs r := by
  let a := m.update 1 32
  let q := a.update 0 (↑xs.length)
  let r := q.update 1 (↑(base xs.length))
  have big : 32 ≤ base xs.length := le_max_left ..
  have room : base xs.length + 7 < limit xs.length := by unfold limit; omega
  have eq : base xs.length = 32 * xs.length := by unfold base; omega
  have ptr : a 0 = ↑(base xs.length + 7) := by simp [a, Finsupp.update_apply, inv.ptr]
  have den : a 1 = 32 := by simp [a]
  have len : q 0 = ↑xs.length := by simp [q]
  have factor : q 1 = 32 := by simp [q, Finsupp.update_apply, den]
  have c : Path P (limit xs.length) (rate w) (e + 24) m (e + 25) a 1 := by
    refine .one (h.fetch 24 (.const 1 32) rfl) (by simp [permitted]; omega) rfl ?_
    change 8 ≤ rate w
    unfold rate; omega
  have d : Path P (limit xs.length) (rate w) (e + 25) a (e + 26) q 1 := by
    refine .one (h.fetch 25 (.ediv 0 0 1) rfl) (by simp [permitted]; omega) ?_ ?_
    · have div : a 0 / a 1 = ↑xs.length := by rw [ptr, den]; omega
      simp only [CVPMachine.RAM.Instr.exec, div, q]
    · change 2 + (bits (a 0) + 1) * (bits (a 1) + 1) ≤ _
      rw [ptr, den]
      change 2 + ((base xs.length + 7).size + 1) * 7 ≤ rate w
      have := h.size room.le
      unfold rate; omega
  have mul : Path P (limit xs.length) (rate w) (e + 26) q (e + 27) r 1 := by
    refine .one (h.fetch 26 (.mul 1 0 1) rfl) (by simp [permitted]; omega) ?_ ?_
    · have val : q 0 * q 1 = ↑(base xs.length) := by rw [len, factor]; omega
      simp only [CVPMachine.RAM.Instr.exec, val, r]
    · change 3 + (bits (q 0) + 1) * (bits (q 1) + 1) ≤ _
      rw [len, factor]
      change 3 + (xs.length.size + 1) * 7 ≤ rate w
      have := h.len
      unfold rate; omega
  have keep (j : ℕ) (hj : 2 ≤ j) : r j = m j := by
    simp [r, q, a, Finsupp.update_apply, show j ≠ 1 by omega, show j ≠ 0 by omega]
  refine ⟨r, (c.seq d).seq mul, ⟨?_, by simp [r], ?_, ?_⟩⟩
  · simp [r, Finsupp.update_apply, len]
  · intro i hi _
    exact (keep _ (by omega)).trans (inv.saved i (by omega))
  · intro i hi hi'
    exact (keep _ (by omega)).trans (inv.source _ (by omega) (by omega))

/-- No leading tag or padding is assumed, including when there are no tags. -/
theorem bank (h : Placed P e xs.length w) :
    ∃ r, Path P (limit xs.length) (rate w) e (loadBits xs) (e + 27) r (bankSteps xs.length) ∧
      Bank xs r := by
  have pc (i : ℕ) (hi : i ≤ 42) : (e + i).size ≤ w :=
    (Nat.size_le_size (Nat.add_le_add_left hi e)).trans h.pc
  have start : Path P (limit xs.length) (rate w) e (loadBits xs)
      (if 0 < xs.length then e + 3 else e + 1) (loadBits xs) 1 := by
    refine .one (h.fetch 0 (.jmpPos 0 (e + 3)) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec]
    · change 1 + (e + 3).size + bits (loadBits xs 0) ≤ rate w
      rw [loadBits_header]
      change 1 + (e + 3).size + xs.length.size ≤ rate w
      have := pc 3 (by decide)
      have := h.len
      unfold rate; omega
  by_cases pos : 0 < xs.length
  · rw [ite_eq_left pos] at start
    obtain ⟨u, path, inv⟩ := spill h pos
    obtain ⟨r, last, done⟩ := restore h pos inv
    rw [bankSteps, ite_eq_right pos.ne']
    exact ⟨r, (start.seq path).seq last, done⟩
  rw [ite_eq_right pos] at start
  have nil : xs.length = 0 := by omega
  let a := (loadBits xs).update 1 32
  have one : a 1 = 32 := by simp [a]
  have c : Path P (limit xs.length) (rate w) (e + 1) (loadBits xs) (e + 2) a 1 := by
    have hi : 1 < limit xs.length := by unfold limit; omega
    refine .one (h.fetch 1 (.const 1 32) rfl) (by simp [permitted, hi]) rfl ?_
    change 8 ≤ rate w
    unfold rate; omega
  have j : Path P (limit xs.length) (rate w) (e + 2) a (e + 27) a 1 := by
    refine .one (h.fetch 2 (.jmpPos 1 (e + 27)) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, one]
    · change 2 + (e + 27).size + bits (a 1) ≤ _
      rw [one]
      change 2 + (e + 27).size + 6 ≤ rate w
      have := pc 27 (by decide)
      unfold rate; omega
  rw [bankSteps, ite_eq_left nil]
  refine ⟨a, (start.seq c).seq j, ⟨?_, ?_, by intros; omega, by intros; omega⟩⟩
  · simp [a, Finsupp.update_apply]
  · rw [one, nil]; rfl

end CVPBase.RAM.Relocate
