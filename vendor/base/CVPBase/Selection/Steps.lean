/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Program

/-! # Charged execution of the initialization, test and score-reading blocks -/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm
open CVPBase.RAM
variable {P : Program} {e w : ℕ}

/-- Translate an instruction offset into an actual fetch in the host program. -/
theorem Placed.fetch (h : Placed P e w) (j : ℕ) (op : Instr)
    (hget : (code e)[j]? = some op) : P[e + j]? = some op :=
  (h.atCode j (List.getElem?_eq_some_iff.mp hget).choose).trans hget

/-- Load the head and its address as the initial winner in four instructions. -/
theorem begin_scan (h : Placed P e w) (m : Memory) (b n : ℕ) (x : ℤ)
    (low : 8 ≤ b) (hc : m 0 = ↑(n + 1)) (hb : m 1 = ↑b) (hx : m b = x)
    (bw : b.size ≤ w) (xw : bits x ≤ w) :
    ∃ u, Path P 8 (rate w) e m (e + 4) u 4 ∧ Ready u b b n (0, x) := by
  let m₁ := m.update 6 1
  let m₂ := m₁.update 7 0
  let m₃ := m₂.update 2 x
  let m₄ := m₃.update 3 (↑b)
  have a : Path P 8 (rate w) e m (e + 1) m₁ 1 := by
    refine .one (h.fetch 0 (.const 6 1) rfl) rfl rfl ?_
    change 5 ≤ 16 + 2 * w
    omega
  have c : Path P 8 (rate w) (e + 1) m₁ (e + 2) m₂ 1 := by
    refine .one (h.fetch 1 (.const 7 0) rfl) rfl rfl ?_
    change 4 ≤ 16 + 2 * w
    omega
  have ptr : m₂ 1 = ↑b := by simp [m₂, m₁, Finsupp.update_apply, hb]
  have val : m₂ (m₂ 1).toNat = x := by
    rw [ptr, Int.toNat_natCast, (a.seq c).frame (a := b) (by omega), hx]
  have d : Path P 8 (rate w) (e + 2) m₂ (e + 3) m₃ 1 := by
    refine .one (h.fetch 2 (.load 2 1) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, val, m₃]
    · change 4 + bits (m₂ 1) + bits (m₂ (m₂ 1).toNat) ≤ 16 + 2 * w
      rw [val, ptr]
      change 4 + b.size + bits x ≤ _
      omega
  have src : m₃ 1 = ↑b := by simp [m₃, Finsupp.update_apply, ptr]
  have zero : m₃ 7 = 0 := by simp [m₃, m₂, Finsupp.update_apply]
  have f : Path P 8 (rate w) (e + 3) m₃ (e + 4) m₄ 1 := by
    refine .one (h.fetch 3 (.add 3 1 7) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, src, zero, m₄]
    · change 7 + bits (m₃ 1) + bits (m₃ 7) ≤ 16 + 2 * w
      rw [src, zero]
      change 7 + b.size + 0 ≤ _
      omega
  refine ⟨m₄, ((a.seq c).seq d).seq f, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [m₄, m₃, m₂, m₁, Finsupp.update_apply, hc, hb]

/-- The test decrements the count, then branches to the next entry or the return jump. -/
theorem test_count (h : Placed P e w) (m : Memory) (b a n : ℕ) (p : ℕ × ℤ)
    (hm : Ready m b a n p) (hn : (n + 1).size ≤ w) :
    Path P 8 (rate w) (e + 4) m (if n = 0 then e + 6 else e + 7) (m.update 0 n) 2 := by
  let u := m.update 0 n
  have d : Path P 8 (rate w) (e + 4) m (e + 5) u 1 := by
    refine .one (h.fetch 4 (.sub 0 0 6) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, hm.count, hm.one, u]
    · change 4 + bits (m 0) + bits (m 6) ≤ 16 + 2 * w
      rw [hm.count, hm.one]
      change 4 + (n + 1).size + 1 ≤ _
      omega
  have hn' : n.size ≤ w := (Nat.size_le_size (by omega : n ≤ n + 1)).trans hn
  have j : Path P 8 (rate w) (e + 5) u (if n = 0 then e + 6 else e + 7) u 1 := by
    refine .one (h.fetch 5 (.jmpPos 0 (e + 7)) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, u, Finsupp.update_apply]
      split <;> split <;> omega
    · change 1 + addressBits (e + 7) + bits (u 0) ≤ 16 + 2 * w
      rw [show u 0 = ↑n by simp [u]]
      change 1 + addressBits (e + 7) + n.size ≤ _
      have := h.dest 7 (by decide)
      omega
  exact d.seq j

/-- A branch on the unit register transfers control without changing memory. -/
theorem jump_always (h : Placed P e w) (m : Memory) (i j : ℕ)
    (hf : (code e)[i]? = some (.jmpPos 6 (e + j))) (hj : j ≤ 15) (hone : m 6 = 1) :
    Path P 8 (rate w) (e + i) m (e + j) m 1 := by
  refine .one (h.fetch i _ hf) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, hone]
  · change 4 + addressBits (e + j) + bits (m 6) ≤ 16 + 2 * w
    rw [hone]
    change 4 + addressBits (e + j) + 1 ≤ _
    have := h.dest j hj
    omega

end CVPBase.Selection.Program
