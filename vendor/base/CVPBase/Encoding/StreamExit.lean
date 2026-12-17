/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamStep

/-!
# Clean and truncated returns

The count comes from the actual write cursor. A truncated record may
consume some length bits, but the output cursor remains unchanged.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM CVPBase.Encoding

variable {P : Program} {e stop w dst a : ℕ} {m : Memory} {xs : List Bool}

/-- A terminal state for a decoded prefix and its possibly incomplete suffix.
Only the successful exit certifies that the entire input was consumed. -/
structure Exit (stop dst : ℕ) (xs : List Bool) (m : Memory) : Prop extends Stable stop dst m where
  /-- At a truncation the guard stops after the last affordable unary one. -/
  cursor : m 1 = ↑(stop - xs.length + xs.length / 2)
  /-- One for clean completion, zero for a truncated field. -/
  flag : m 9 = if xs = [] then 1 else 0
  /-- Number of complete integers stored since address 30. -/
  count : m 11 = ↑(dst - 30)

/-- Read the output cursor to compute the number of committed records. -/
private theorem count (h : Placed P e stop w) (s : Stable stop dst m)
    (lo : 30 ≤ dst) (hi : dst ≤ stop) (cursor : m 1 = ↑(stop - xs.length + xs.length / 2))
    (flag : m 9 = if xs = [] then 1 else 0) :
    ∃ r, Path P 12 (rate w) (e + 44) m (e + 46) r 2 ∧ Exit stop dst xs r := by
  let u := m.update 10 30
  let r := u.update 11 (↑(dst - 30))
  have c : Path P 12 (rate w) (e + 44) m (e + 45) u 1 := by
    refine .one (h.fetch 44 (.const 10 30) rfl) rfl rfl ?_
    change 10 ≤ rate w
    unfold rate; omega
  have out : u 7 = ↑dst := by simp [u, Finsupp.update_apply, s.out]
  have base : u 10 = 30 := by simp [u]
  have sub : Path P 12 (rate w) (e + 45) u (e + 46) r 1 := by
    refine .one (h.fetch 45 (.sub 11 7 10) rfl) rfl ?_ ?_
    · have eq : u 7 - u 10 = ↑(dst - 30) := by rw [out, base]; omega
      simp only [CVPMachine.RAM.Instr.exec, eq, r]
    · change 12 + bits (u 7) + bits (u 10) ≤ _
      rw [out, base]
      change 12 + dst.size + 5 ≤ rate w
      have := h.size hi
      unfold rate; omega
  refine ⟨r, c.seq sub, (s.update 10 30 (by decide)).update 11 _ (by decide), ?_, ?_, by simp [r]⟩
  · simp [r, u, Finsupp.update_apply, cursor]
  · simp [r, u, Finsupp.update_apply, flag]

/-- The empty suffix returns success. This includes the completely empty stream. -/
private theorem clean (h : Placed P e stop w) (s : Stable stop dst m)
    (lo : 30 ≤ dst) (hi : dst ≤ stop) (ptr : m 1 = ↑stop) :
    ∃ r, Path P 12 (rate w) (e + 3) m (e + 46) r 7 ∧ Exit stop dst [] r := by
  obtain ⟨u, path, state, next⟩ := test h s ptr le_rfl
  rw [ite_eq_right (Nat.lt_irrefl stop)] at path
  have enter := path.seq (h.jump 5 41 rfl (by decide) state.one)
  let v := u.update 9 1
  have yes : Path P 12 (rate w) (e + 41) u (e + 42) v 1 := by
    refine .one (h.fetch 41 (.const 9 1) rfl) rfl rfl ?_
    change 6 ≤ rate w
    unfold rate; omega
  have sv : Stable stop dst v := state.update 9 1 (by decide)
  have skip := h.jump 42 44 rfl (by decide) sv.one
  obtain ⟨r, last, done⟩ := count (xs := []) h sv lo hi
    (by simp [v, Finsupp.update_apply, next]) (by simp [v])
  exact ⟨r, ((enter.seq yes).seq skip).seq last, done⟩

/-- A partial field exits without loading the next bit or writing a partial result. -/
private theorem truncated (h : Placed P e stop w) (s : Stable stop dst m)
    (lo : 30 ≤ dst) (hi : dst ≤ a) (ptr : m 1 = ↑a)
    (endPos : a + xs.length = stop) (input : Slice m a xs) (bad : Truncated xs) :
    ∃ r n, n ≤ 13 * xs.length + 7 ∧ Path P 12 (rate w) (e + 3) m (e + 46) r n ∧
      Exit stop dst xs r := by
  obtain ⟨ne, k, rest, eq, low, high⟩ := bad
  have len : xs.length = k + rest.length := by rw [eq, List.length_append, List.length_replicate]
  have pos := List.length_pos_iff.mpr ne
  obtain ⟨u, path, state, next⟩ := test h s ptr (by omega)
  rw [ite_eq_left (by omega : a < stop)] at path
  have raw := input.keep path (by omega)
  rw [eq] at raw
  obtain ⟨v, run, inv⟩ := ones h state next (by omega) k (by omega) raw.ones
  obtain ⟨q, branch, endScan⟩ := guard h inv (by omega) (by omega)
  rw [ite_eq_right (by omega : ¬a + k + k + 1 < stop)] at branch
  have leave := branch.seq (h.jump 11 43 rfl (by decide) endScan.one)
  let t := q.update 9 0
  have no : Path P 12 (rate w) (e + 43) q (e + 44) t 1 := by
    refine .one (h.fetch 43 (.const 9 0) rfl) rfl rfl ?_
    change 5 ≤ rate w
    unfold rate; omega
  have st : Stable stop dst t := endScan.toStable.update 9 0 (by decide)
  have cursor : t 1 = ↑(stop - xs.length + xs.length / 2) := by
    have seek : t 1 = ↑(a + k) := by simp [t, Finsupp.update_apply, endScan.ptr]
    rw [seek]; omega
  obtain ⟨r, last, done⟩ := count h st lo (by omega) cursor (by simp [t, ne])
  exact ⟨r, _, by omega, (((path.seq run).seq leave).seq no).seq last, done⟩

/-- Either return uses only low registers, preserving all previously written cells. -/
theorem finish (h : Placed P e stop w) (s : Stable stop dst m)
    (lo : 30 ≤ dst) (hi : dst ≤ a) (ptr : m 1 = ↑a)
    (endPos : a + xs.length = stop) (input : Slice m a xs) (endKind : xs = [] ∨ Truncated xs) :
    ∃ r n, n ≤ 13 * xs.length + 7 ∧ Path P 12 (rate w) (e + 3) m (e + 46) r n ∧
      Exit stop dst xs r := by
  rcases endKind with rfl | bad
  · have eq : a = stop := by simpa using endPos
    subst a
    obtain ⟨r, path, done⟩ := clean h s lo hi ptr
    exact ⟨r, 7, by simp, path, done⟩
  · exact truncated h s lo hi ptr endPos input bad

end CVPBase.IntegerStream
