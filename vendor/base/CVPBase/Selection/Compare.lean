/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Steps

/-! # Reading a new score and performing one stable comparison -/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm
open CVPBase.RAM
variable {P : Program} {e w : ℕ}

/-- Decrement the count and read the next score while retaining the incumbent and its
address. -/
theorem read_next (h : Placed P e w) (m : Memory) (b a n : ℕ) (p : ℕ × ℤ) (x : ℤ)
    (hm : Ready m b a (n + 1) p) (hlo : 8 ≤ a) (hx : m (a + 1) = x)
    (hn : (n + 2).size ≤ w) (ha : (a + 1).size ≤ w) (hw : bits x ≤ w) :
    ∃ u, Path P 8 (rate w) (e + 4) m (e + 9) u 4 ∧ Ready u b (a + 1) n p ∧ u 4 = x := by
  let m₁ := m.update 0 (↑(n + 1))
  let m₂ := m₁.update 1 (↑(a + 1))
  let m₃ := m₂.update 4 x
  have c : Path P 8 (rate w) (e + 4) m (e + 7) m₁ 2 :=
    test_count h m b a (n + 1) p hm hn
  have ptr : m₁ 1 = ↑a := by simp [m₁, Finsupp.update_apply, hm.cursor]
  have one : m₁ 6 = 1 := by simp [m₁, Finsupp.update_apply, hm.one]
  have inc : Path P 8 (rate w) (e + 7) m₁ (e + 8) m₂ 1 := by
    refine .one (h.fetch 7 (.add 1 1 6) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ptr, one, m₂]
    · change 6 + bits (m₁ 1) + bits (m₁ 6) ≤ 16 + 2 * w
      rw [ptr, one]
      change 6 + a.size + 1 ≤ _
      have hsize : a.size ≤ w := (Nat.size_le_size (Nat.le_succ a)).trans ha
      omega
  have next : m₂ 1 = ↑(a + 1) := by simp [m₂]
  have value : m₂ (m₂ 1).toNat = x := by
    rw [next, Int.toNat_natCast, (c.seq inc).frame (a := a + 1) (by omega), hx]
  have read : Path P 8 (rate w) (e + 8) m₂ (e + 9) m₃ 1 := by
    refine .one (h.fetch 8 (.load 4 1) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, value, m₃]
    · change 5 + bits (m₂ 1) + bits (m₂ (m₂ 1).toNat) ≤ 16 + 2 * w
      rw [value, next]
      change 5 + (a + 1).size + bits x ≤ _
      omega
  refine ⟨m₃, (c.seq inc).seq read, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [m₃, m₂, m₁, Finsupp.update_apply, hm.score, hm.pointer, hm.one, hm.zero]

/-- Replacement copies the actual address along with its score. -/
theorem replace (h : Placed P e w) (m : Memory) (b i n : ℕ) (p : ℕ × ℤ) (x : ℤ)
    (hm : Ready m b (b + i) n p) (hx : m 4 = x)
    (hi : (b + i).size ≤ w) (hw : bits x ≤ w) :
    ∃ u, Path P 8 (rate w) (e + 12) m (e + 4) u 3 ∧ Ready u b (b + i) n (i, x) := by
  let v := m.update 2 x
  let u := v.update 3 (↑(b + i))
  have copy : Path P 8 (rate w) (e + 12) m (e + 13) v 1 := by
    refine .one (h.fetch 12 (.add 2 4 7) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, hx, hm.zero, v]
    · change 9 + bits (m 4) + bits (m 7) ≤ 16 + 2 * w
      rw [hx, hm.zero]
      change 9 + bits x + 0 ≤ _
      omega
  have src : v 1 = ↑(b + i) := by simp [v, Finsupp.update_apply, hm.cursor]
  have zero : v 7 = 0 := by simp [v, Finsupp.update_apply, hm.zero]
  have save : Path P 8 (rate w) (e + 13) v (e + 14) u 1 := by
    refine .one (h.fetch 13 (.add 3 1 7) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, src, zero, u]
    · change 7 + bits (v 1) + bits (v 7) ≤ 16 + 2 * w
      rw [src, zero]
      change 7 + (b + i).size + 0 ≤ _
      omega
  have back := jump_always h u 14 4 rfl (by decide) (by simp [u, v, Finsupp.update_apply, hm.one])
  refine ⟨u, (copy.seq save).seq back, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [u, v, Finsupp.update_apply, hm.cursor, hm.count, hm.one, hm.zero]

/-- Signed subtraction tests strict improvement. Equality takes the skip branch. -/
theorem compare_step (h : Placed P e w) (m : Memory) (b i n : ℕ) (p : ℕ × ℤ) (x : ℤ)
    (hm : Ready m b (b + i) n p) (hx : m 4 = x)
    (hi : (b + i).size ≤ w) (hp : bits p.2 ≤ w) (hw : bits x ≤ w) :
    ∃ u k, k ≤ 5 ∧ Path P 8 (rate w) (e + 9) m (e + 4) u k ∧
      Ready u b (b + i) n (update p i x) := by
  let v := m.update 5 (p.2 - x)
  have subtract : Path P 8 (rate w) (e + 9) m (e + 10) v 1 := by
    refine .one (h.fetch 9 (.sub 5 2 4) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, hx, hm.score, v]
    · change 9 + bits (m 2) + bits (m 4) ≤ 16 + 2 * w
      rw [hm.score, hx]
      omega
  have hv : Ready v b (b + i) n p := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [v, Finsupp.update_apply, hm.cursor, hm.count, hm.one, hm.zero, hm.score, hm.pointer]
  have hd : v 5 = p.2 - x := by simp [v]
  have jump : Path P 8 (rate w) (e + 10) v (if x < p.2 then e + 12 else e + 11) v 1 := by
    refine .one (h.fetch 10 (.jmpPos 5 (e + 12)) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, hd]
    · change 4 + addressBits (e + 12) + bits (v 5) ≤ 16 + 2 * w
      rw [hd]
      have := h.dest 12 (by decide)
      have := bits_sub_le hp hw
      omega
  unfold update
  split
  · next better =>
    rw [ite_eq_left better] at jump
    obtain ⟨u, path, result⟩ := replace h v b i n p x hv
      (by simp [v, Finsupp.update_apply, hx]) hi hw
    exact ⟨u, 5, le_rfl, (subtract.seq jump).seq path, result⟩
  · next worse =>
    rw [ite_eq_right worse] at jump
    have back := jump_always h v 11 4 rfl (by decide) hv.one
    exact ⟨v, 3, by decide, (subtract.seq jump).seq back, hv⟩

end CVPBase.Selection.Program
