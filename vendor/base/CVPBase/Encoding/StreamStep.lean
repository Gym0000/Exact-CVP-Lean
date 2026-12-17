/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamField

/-!
# Writing the next integer

The only indirect write is to the first unused output cell. In particular
an old value there, including a nonzero one overwritten by zero, is harmless.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM CVPBase.Encoding

variable {P : Program} {e stop w dst a : ℕ} {m : Memory} {xs : List Bool} {f : Signed}

/-- The outer loop tests whether the input cursor has reached the end. -/
theorem test (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a) (ha : a ≤ stop) :
    ∃ r, Path P 12 (rate w) (e + 3) m (if a < stop then e + 6 else e + 5) r 2 ∧
      Stable stop dst r ∧ r 1 = ↑a := by
  let r := m.update 9 (↑stop - ↑a)
  have diff : r 9 = ↑stop - ↑a := by simp [r]
  have branch : Path P 12 (rate w) (e + 4) r (if a < stop then e + 6 else e + 5) r 1 := by
    refine .one (h.fetch 4 (.jmpPos 9 (e + 6)) rfl) rfl ?_ ?_
    · have eq : 0 < r 9 ↔ a < stop := by rw [diff]; omega
      simp only [CVPMachine.RAM.Instr.exec, eq]
    · change 5 + (e + 6).size + bits (r 9) ≤ _
      rw [diff]
      have hz : bits ((↑stop : ℤ) - ↑a) ≤ w := h.size (by omega)
      have := h.target (by decide : 6 ≤ 46)
      unfold rate; omega
  exact ⟨r, (remaining h s ptr ha 3 rfl).seq branch, s.update 9 _ (by decide),
    by simp [r, Finsupp.update_apply, ptr]⟩

/-- Store the signed value, preserve earlier output cells, and return to the test. -/
private theorem put (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a)
    (lo : 12 ≤ dst) (hi : dst < stop) {z : ℤ} (val : m 0 = z) (small : bits z ≤ w) :
    ∃ r, Path P (dst + 1) (rate w) (e + 38) m (e + 3) r 3 ∧ Stable stop (dst + 1) r ∧
      r 1 = ↑a ∧ r dst = z ∧ ∀ j, 12 ≤ j → j < dst → r j = m j := by
  let u := m.update dst (m 0)
  let r := u.update 7 (↑(dst + 1))
  have size := h.size hi.le
  have store : Path P (dst + 1) (rate w) (e + 38) m (e + 39) u 1 := by
    refine .store (h.fetch 38 (.store 7 0) rfl) s.out (by omega) ?_
    change 4 + bits (m 7) + bits (m 0) ≤ _
    rw [s.out, val]
    change 4 + dst.size + bits z ≤ rate w
    unfold rate; omega
  have state : Stable stop dst u := s.update dst _ (by omega)
  have advance : Path P 12 (rate w) (e + 39) u (e + 40) r 1 := by
    refine .one (h.fetch 39 (.add 7 7 8) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, state.out, state.one, r]
    · change 11 + bits (u 7) + bits (u 8) ≤ _
      rw [state.out, state.one]
      change 11 + dst.size + 1 ≤ rate w
      unfold rate; omega
  have after : Stable stop (dst + 1) r :=
    ⟨by simp [r, Finsupp.update_apply, state.last], by simp [r],
      by simp [r, Finsupp.update_apply, state.one]⟩
  have back := advance.seq (h.jump 40 3 rfl (by decide) after.one)
  refine ⟨r, store.seq (back.widen (by omega)), after, ?_, ?_, ?_⟩
  · simp [r, u, Finsupp.update_apply, show 1 ≠ dst by omega, ptr]
  · rw [back.frame lo]; simp [u, val]
  · intro j low high
    rw [back.frame low]; simp [u, Finsupp.update_apply, high.ne]

/-- One complete field, including the outer test, the actual header and digit
reads, the store and all control transfers up to the next outer test. -/
theorem step (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a)
    (lo : 12 ≤ dst) (hi : dst < a) (room : a + f.wire.length ≤ stop)
    (small : f.digits.length ≤ w) (input : Slice m a (f.wire ++ xs)) :
    ∃ r, Path P (dst + 1) (rate w) (e + 3) m (e + 3) r (19 * f.digits.length + 26) ∧
      Stable stop (dst + 1) r ∧ r 1 = ↑(a + f.wire.length) ∧ r dst = f.integer ∧
      ∀ j, 12 ≤ j → j < dst → r j = m j := by
  have pos : a < stop := by have := f.wire_length; omega
  obtain ⟨u, beginStep, state, cursor⟩ := test h s ptr pos.le
  rw [ite_eq_left pos] at beginStep
  obtain ⟨v, parse, curr, val, after⟩ :=
    field h state cursor (by omega) room small (input.keep beginStep (by omega))
  obtain ⟨r, write, next, ptr', value, keep⟩ :=
    put h curr after lo (by omega) val ((integer_width f).trans small)
  have work := beginStep.seq parse
  rw [show 19 * f.digits.length + 26 = 2 + (19 * f.digits.length + 21) + 3 by omega]
  exact ⟨r, (work.widen (by omega)).seq write, next, ptr', value,
    fun j low high => (keep j low high).trans (work.frame low)⟩

end CVPBase.IntegerStream
