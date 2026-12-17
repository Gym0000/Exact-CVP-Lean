/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.RelocateInit

/-!
# A single iteration of the tagged input copy

The temporary is cell 8. Every indirect read is from cell 9 or later
and precedes the write to a disjoint destination address.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

variable {P : Program} {e w i : ℕ} {xs : List Bool} {m : Memory}

/-- Both loop exits use the same known positive register. -/
theorem jump (h : Placed P e xs.length w) (a b : ℕ)
    (op : (code e)[a]? = some (.jmpPos 2 (e + b))) (hb : b ≤ 42) (one : m 2 = 1) :
    Path P (limit xs.length) (rate w) (e + a) m (e + b) m 1 := by
  refine .one (h.fetch a _ op) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, one]
  · change 3 + (e + b).size + bits (m 2) ≤ _
    rw [one]
    change 3 + (e + b).size + 1 ≤ rate w
    have := (Nat.size_le_size (Nat.add_le_add_left hb e)).trans h.pc
    unfold rate; omega

/-- The signed loop count fits even if the spill was longer than the input. -/
theorem left_width (h : Placed P e xs.length w) (inv : Carry xs m i)
    (hi : i ≤ max 8 xs.length) : bits (m 5) ≤ w := by
  rw [inv.left]
  apply h.size (a := ((xs.length : ℤ) - ↑i).natAbs)
  unfold limit
  omega

/-- Read the next actual tag and store it through the destination pointer. -/
private theorem transfer (h : Placed P e xs.length w) (inv : Carry xs m i)
    (lo : 8 ≤ i) (hi : i < xs.length) :
    let a := m.update 8 (loadBits xs (i + 1))
    Path P (limit xs.length) (rate w) (e + 36) m (e + 38)
      (a.update (base xs.length + i) (a 8)) 2 := by
  intro a
  have big : 32 ≤ base xs.length := le_max_left ..
  have room : base xs.length + i < limit xs.length := by unfold limit; omega
  have tag := tag_width xs (i + 1) (by omega)
  have read : Path P (limit xs.length) (rate w) (e + 36) m (e + 37) a 1 := by
    refine .one (h.fetch 36 (.load 8 7) rfl) (by simp [permitted]; omega) ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, inv.src, Int.toNat_natCast,
        inv.unread i le_rfl hi, a]
    · change 8 + bits (m 7) + bits (m (m 7).toNat) ≤ _
      rw [inv.src, Int.toNat_natCast, inv.unread i le_rfl hi]
      change 8 + (i + 1).size + bits (loadBits xs (i + 1)) ≤ rate w
      have := h.size (show i + 1 ≤ limit xs.length by omega)
      unfold rate; omega
  have ptr : a 6 = ↑(base xs.length + i) := by simp [a, Finsupp.update_apply, inv.dst]
  refine read.seq (.store (h.fetch 37 (.store 6 8) rfl) ptr room ?_)
  change 8 + bits (a 6) + bits (a 8) ≤ _
  rw [ptr, show a 8 = loadBits xs (i + 1) by simp [a]]
  change 8 + (base xs.length + i).size + bits (loadBits xs (i + 1)) ≤ rate w
  have := h.size room.le
  unfold rate; omega

/-- The body, including its back edge, advances both cursors exactly once. -/
theorem body (h : Placed P e xs.length w) (inv : Carry xs m i) (lo : 8 ≤ i)
    (hi : i < xs.length) :
    ∃ r, Path P (limit xs.length) (rate w) (e + 36) m (e + 34) r 6 ∧ Carry xs r (i + 1) := by
  let b := base xs.length
  let a := m.update 8 (loadBits xs (i + 1))
  let t := a.update (b + i) (a 8)
  let u := t.update 7 (↑(i + 1 + 1))
  let v := u.update 6 (↑(b + (i + 1)))
  let r := v.update 5 ((xs.length : ℤ) - ↑(i + 1))
  have big : 32 ≤ b := le_max_left ..
  have sep : xs.length < b - 1 := (separation _).2
  have room : b + i < limit xs.length := by unfold limit b; omega
  have keep (j : ℕ) (hj : j < 8) : t j = m j := by
    simp [t, a, Finsupp.update_apply, show j ≠ b + i by omega, show j ≠ 8 by omega]
  have step : t 2 = 1 := (keep _ (by decide)).trans inv.unit
  have src : t 7 = ↑(i + 1) := (keep _ (by decide)).trans inv.src
  have dst : u 6 = ↑(b + i) := by
    simp [u, Finsupp.update_apply, keep 6 (by decide), inv.dst, b]
  have one : u 2 = 1 := by simp [u, Finsupp.update_apply, step]
  have unit : v 2 = 1 := by simp [v, Finsupp.update_apply, one]
  have five : v 5 = m 5 := by simp [v, u, Finsupp.update_apply, keep 5 (by decide)]
  have nextSrc : Path P 8 (rate w) (e + 38) t (e + 39) u 1 := by
    refine .one (h.fetch 38 (.add 7 7 2) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, src, step, u]
    · change 9 + bits (t 7) + bits (t 2) ≤ _
      rw [src, step]
      change 9 + (i + 1).size + 1 ≤ rate w
      have := h.size (show i + 1 ≤ limit xs.length by omega)
      unfold rate; omega
  have nextDst : Path P 8 (rate w) (e + 39) u (e + 40) v 1 := by
    refine .one (h.fetch 39 (.add 6 6 2) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, dst, one, v, add_assoc]
    · change 9 + bits (u 6) + bits (u 2) ≤ _
      rw [dst, one]
      change 9 + (b + i).size + 1 ≤ rate w
      have := h.size room.le
      unfold rate; omega
  have dec : Path P 8 (rate w) (e + 40) v (e + 41) r 1 := by
    refine .one (h.fetch 40 (.sub 5 5 2) rfl) rfl ?_ ?_
    · have eq : v 5 - v 2 = (xs.length : ℤ) - ↑(i + 1) := by rw [five, inv.left, unit]; omega
      simp only [CVPMachine.RAM.Instr.exec, eq, r]
    · change 9 + bits (v 5) + bits (v 2) ≤ _
      rw [five, unit]
      change 9 + bits (m 5) + 1 ≤ rate w
      have := left_width h inv (by omega)
      unfold rate; omega
  have move := (nextSrc.seq nextDst).seq dec
  have two : r 2 = 1 := by simp [r, Finsupp.update_apply, unit]
  have same (j : ℕ) (hj : 8 < j) (ne : j ≠ b + i) : r j = m j := by
    rw [move.frame hj.le]
    simp [t, a, Finsupp.update_apply, ne, show j ≠ 8 by omega]
  have ptr : Pointers xs r := by
    have low (j : ℕ) (hj : j < 4) : r j = m j := by
      simp [r, v, u, Finsupp.update_apply, show j ≠ 5 by omega, show j ≠ 6 by omega,
        show j ≠ 7 by omega, keep j (by omega)]
    exact ⟨(low 0 (by decide)).trans inv.len, (low 1 (by decide)).trans inv.ptr,
      (low 3 (by decide)).trans inv.addr⟩
  have path := (transfer h inv lo hi).seq (move.widen (show 8 ≤ limit xs.length by omega))
  refine ⟨r, path.seq (jump h 41 34 rfl (by decide) two), ⟨ptr, two, by simp [r], ?_, ?_,
    (same (b - 1) (by omega) (by omega)).trans inv.header, ?_, ?_⟩⟩
  · simp [r, v, Finsupp.update_apply, b]
  · simp [r, v, u, Finsupp.update_apply]
  · intro j hj hj'
    by_cases eq : j = i
    · subst j
      change r (b + i) = _
      rw [move.frame (by omega)]
      simp [t, a]
    exact (same (b + j) (by omega) (by omega)).trans (inv.copied _ (by omega) hj')
  · intro j hj hj'
    exact (same (j + 1) (by omega) (by omega)).trans (inv.unread _ (by omega) hj')

end CVPBase.RAM.Relocate
