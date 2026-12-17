/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.RelocateCode

/-!
# Saving the low input cells without a scratch register

For nonempty inputs, five doublings of the length yield a safe address.
Only after saving the first tag can its old cell serve as the unit
increment. The following seven stores are unconditional. Short inputs
are padded by existing zero cells and still retain their original length.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

variable {P : Program} {e w : ℕ} {xs : List Bool} {mem : Memory}

/-- Double the length in place without writing any tag cell. -/
private theorem grow (h : Placed P e xs.length w) (k : ℕ) (hk : k < 5) :
    Path P (limit xs.length) (rate w) (e + 3) (loadBits xs)
      (e + 3 + (k + 1)) ((loadBits xs).update 0 (↑(xs.length * 2 ^ (k + 1)))) (k + 1) := by
  have op (j : ℕ) (hj : j < 5) : P[e + 3 + j]? = some (.add 0 0 0) := by
    rw [Nat.add_assoc]
    apply h.fetch
    obtain rfl | rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    all_goals rfl
  have lo : 0 < limit xs.length := by unfold limit; omega
  induction k with
  | zero =>
    refine .one (op 0 hk) (by simp [permitted, lo]) ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, mul_two]
    · change 1 + bits (loadBits xs 0) + bits (loadBits xs 0) ≤ rate w
      rw [loadBits_header]
      change 1 + xs.length.size + xs.length.size ≤ rate w
      have := h.len
      unfold rate; omega
  | succ k ih =>
    refine (ih (by omega)).seq (.one (op (k + 1) hk) (by simp [permitted, lo]) ?_ ?_)
    · simp [CVPMachine.RAM.Instr.exec, pow_succ, mul_two, mul_add,
        Finsupp.update_idem, add_assoc]
    · let n := xs.length * 2 ^ (k + 1)
      change 1 + bits (((loadBits xs).update 0 n) 0) +
        bits (((loadBits xs).update 0 n) 0) ≤ rate w
      rw [show ((loadBits xs).update 0 (↑n : ℤ)) 0 = ↑n by simp]
      have small : n ≤ xs.length * 32 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ 5))
      have hn : n.size ≤ w := h.size (by unfold limit base; omega)
      change 1 + n.size + n.size ≤ rate w
      unfold rate; omega

/-- During the unrolled spill, the pointer is on the last written cell.
All original input cells except the header and first tag are still intact. -/
structure Spilling (xs : List Bool) (m : Memory) (k : ℕ) : Prop where
  /-- Address of the most recent store. -/
  ptr : m 0 = ↑(base xs.length + k)
  /-- The former first input cell now holds the increment. -/
  one : m 1 = 1
  /-- All cells through offset k have been saved. -/
  saved : ∀ i ≤ k, m (base xs.length + i) = loadBits xs (i + 1)
  /-- The unmodified source region, including any padding. -/
  source : ∀ a, 2 ≤ a → a < base xs.length → m a = loadBits xs a

/-- Preserve the first input bit before installing the increment. -/
private theorem first (h : Placed P e xs.length w) (pos : 0 < xs.length) :
    ∃ r, Path P (limit xs.length) (rate w) (e + 3) (loadBits xs) (e + 10) r 7 ∧
      Spilling xs r 0 := by
  let b := base xs.length
  let m := (loadBits xs).update 0 b
  let u := m.update b (m 1)
  let v := u.update 1 1
  have hb : 32 ≤ b := le_max_left ..
  have room : b < limit xs.length := by unfold limit b; omega
  have eq : xs.length * 2 ^ 5 = b := by unfold b base; omega
  have path := grow h 4 (by decide)
  rw [show 4 + 1 = 5 by rfl, eq] at path
  have ptr : m 0 = ↑b := by simp [m]
  have tag : m 1 = loadBits xs 1 := by simp [m, Finsupp.update_apply]
  have store : Path P (limit xs.length) (rate w) (e + 8) m (e + 9) u 1 := by
    refine .store (h.fetch 8 (.store 0 1) rfl) ptr room ?_
    change 2 + bits (m 0) + bits (m 1) ≤ _
    rw [ptr, tag]
    change 2 + b.size + bits (loadBits xs 1) ≤ rate w
    have := h.size room.le
    have := tag_width xs 1 (by decide)
    unfold rate; omega
  have unit : Path P (limit xs.length) (rate w) (e + 9) u (e + 10) v 1 := by
    refine .one (h.fetch 9 (.const 1 1) rfl) (by simp [permitted]; omega) rfl ?_
    change 3 ≤ rate w
    unfold rate; omega
  refine ⟨v, (path.seq store).seq unit, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [v, u, m, b, Finsupp.update_apply, show 0 ≠ base xs.length by unfold base; omega]
  · simp [v]
  · intro i hi
    obtain rfl : i = 0 := by omega
    change v b = loadBits xs 1
    simp [v, u, Finsupp.update_apply, show b ≠ 1 by omega, tag]
  · intro a ha lt
    have ne : a ≠ b := ne_of_lt lt
    simp [v, u, m, Finsupp.update_apply, ne, show a ≠ 1 by omega, show a ≠ 0 by omega]

/-- Advance the pointer before the next write. The source register is
read from the original input, even if the input is shorter than eight bits. -/
private theorem next (h : Placed P e xs.length w) {k : ℕ} (hk : k < 7)
    (inv : Spilling xs mem k) :
    ∃ v, Path P (limit xs.length) (rate w) (e + 10 + 2 * k) mem
      (e + 10 + 2 * (k + 1)) v 2 ∧ Spilling xs v (k + 1) := by
  let p := base xs.length + (k + 1)
  let u := mem.update 0 p
  let v := u.update p (u (k + 2))
  have lo : 32 ≤ base xs.length := le_max_left ..
  have room : p < limit xs.length := by unfold limit p; omega
  have step : Path P (limit xs.length) (rate w) (e + 10 + 2 * k) mem
      (e + 10 + 2 * k + 1) u 1 := by
    refine .one (i := .add 0 0 1) ?_ (by simp [permitted]; omega) ?_ ?_
    · rw [Nat.add_assoc]
      apply h.fetch
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      all_goals rfl
    · simp [CVPMachine.RAM.Instr.exec, inv.ptr, inv.one, p, u, add_assoc]
    · change 2 + bits (mem 0) + bits (mem 1) ≤ rate w
      rw [inv.ptr, inv.one]
      change 2 + (base xs.length + k).size + 1 ≤ rate w
      have := h.size (show base xs.length + k ≤ limit xs.length by unfold p at room; omega)
      unfold rate; omega
  have ptr : u 0 = ↑p := by simp [u]
  have copy : u (k + 2) = loadBits xs (k + 2) := by
    rw [show u = mem.update 0 p from rfl, Finsupp.update_apply, ite_eq_right (by omega),
      inv.source _ (by omega) (by omega)]
  have store : Path P (limit xs.length) (rate w) (e + 10 + 2 * k + 1) u
      (e + 10 + 2 * (k + 1)) v 1 := by
    rw [show e + 10 + 2 * (k + 1) = e + 10 + 2 * k + 1 + 1 by omega]
    refine .store (p := 0) (src := k + 2) ?_ ptr room ?_
    · rw [show e + 10 + 2 * k + 1 = e + (10 + 2 * k + 1) by omega]
      apply h.fetch
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      all_goals rfl
    · change 1 + (k + 2).size + bits (u 0) + bits (u (k + 2)) ≤ rate w
      rw [ptr, copy]
      change 1 + (k + 2).size + p.size + bits (loadBits xs (k + 2)) ≤ rate w
      have := h.size room.le
      have := tag_width xs (k + 2) (by omega)
      have : (k + 2).size ≤ 4 := Nat.size_le.mpr (by omega)
      unfold rate; omega
  refine ⟨v, step.seq store, ⟨?_, ?_, ?_, ?_⟩⟩
  · change v 0 = ↑p
    rw [show v = u.update p (u (k + 2)) from rfl, Finsupp.update_apply,
      ite_eq_right (by unfold p; omega), ptr]
  · simp [v, u, Finsupp.update_apply, show 1 ≠ p by unfold p; omega, inv.one]
  · intro i hi
    by_cases eq : i = k + 1
    · subst i
      change v p = loadBits xs (k + 2)
      simpa [v] using copy
    · have ne : base xs.length + i ≠ p := by unfold p; omega
      simp [v, u, Finsupp.update_apply, ne, show base xs.length ≠ 0 by omega,
        inv.saved i (by omega)]
  · intro a ha lt
    simp [v, u, Finsupp.update_apply, show a ≠ p by unfold p; omega,
      show a ≠ 0 by omega, inv.source a ha lt]

/-- Eight consecutive saved cells, followed by the original untouched source tail. -/
theorem spill (h : Placed P e xs.length w) (pos : 0 < xs.length) :
    ∃ r, Path P (limit xs.length) (rate w) (e + 3) (loadBits xs) (e + 24) r 21 ∧
      Spilling xs r 7 := by
  have aux (k : ℕ) (hk : k ≤ 7) :
      ∃ r, Path P (limit xs.length) (rate w) (e + 3) (loadBits xs)
        (e + 10 + 2 * k) r (7 + 2 * k) ∧ Spilling xs r k := by
    induction k with
    | zero => exact first h pos
    | succ k ih =>
      obtain ⟨u, path, inv⟩ := ih (by omega)
      obtain ⟨v, last, done⟩ := next h hk inv
      rw [show 7 + 2 * (k + 1) = 7 + 2 * k + 2 by omega]
      exact ⟨v, path.seq last, done⟩
  exact aux 7 le_rfl

end CVPBase.RAM.Relocate
