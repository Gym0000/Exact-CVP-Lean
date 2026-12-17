import ExactCVP.ReleaseDecodeLayout

/-!
# The real countdown and load address

The invariant tracks only the words that can affect an indirect read.
At offset 12 the pointer has already advanced but the counter still
includes the current bit. The store through cell 7 is always above the
control registers, including on a partially decoded stream.
-/

namespace CVPRelease.Decode

open LinftySVP.Algorithm (Program State Memory Instr run run_add run_one step step_deterministic
  deterministicState)
open LinftySVP.Algorithm.Structured (At)
open CVPBase.Encoding (Signed)

variable {P : Program} {s v : State} {m : Memory} {e a L d r k j F : ℕ} {i : Instr}
  {xs tail : List Bool} {fs : List Signed}

/-- Offset in the dynamic parser, measured from its first instruction. -/
private def cursor (a L r : ℕ) (m : Memory) : Prop :=
  257 ≤ m 7 ∧ (4 ≤ r → m 8 = 1) ∧ (r = 8 → m 256 = 1) ∧
  0 ≤ m 0 ∧ ↑a ≤ m 1 ∧
  m 0 + m 1 = (a : ℤ) + L + (if r = 12 then 1 else 0) ∧
  (9 ≤ r → r ≤ 12 → 0 < m 0)

private def front (e : ℕ) : Program :=
  [.const 3 1, .const 4 0, .const 5 0, .const 8 1, .const 9 1, .const 11 0,
   .jmpPos 0 (e+9), .const 256 1, .jmpPos 256 (e+36), .load 2 1, .sub 2 2 8,
   .add 1 1 8, .sub 0 0 8]

private def rest (e : ℕ) : Program :=
  [.jmpPos 3 (e+31), .jmpPos 4 (e+26), .add 2 2 2, .sub 2 8 2, .mul 5 5 2, .store 7 5,
   .add 7 7 8, .add 11 11 8, .const 3 1, .const 9 1, .const 5 0, .const 256 1,
   .jmpPos 256 (e+29), .add 5 5 5, .add 5 5 2, .sub 4 4 8, .const 256 1,
   .jmpPos 256 (e+34), .const 9 0, .add 4 4 2, .add 3 2 5, .const 256 1, .jmpPos 256 (e+6)]

private theorem split (e : ℕ) : Parse.Dynamic.image e = front e ++ rest e := rfl

private theorem front_step (h : cursor a L r m) (lt : r < 13) (hit : (front e)[r]? = some i) :
    cursor a L ((i.exec (e+r) m).1 - e) (i.exec (e+r) m).2 := by
  interval_cases r <;> simp [front] at hit <;> subst i <;>
    simp [cursor, FasterSVP.RAM.Instr.exec, Finsupp.update_apply] at h ⊢ <;>
    (try split_ifs) <;> omega

private theorem rest_step (h : cursor a L r m) (late : 13 ≤ r) (hi : i ∈ rest e) :
    cursor a L ((i.exec (e+r) m).1 - e) (i.exec (e+r) m).2 := by
  have high := h.1
  have one := h.2.1 (by omega)
  have next : let v := i.exec (e+r) m
      (v.1 = e+6 ∨ e+13 ≤ v.1) ∧ v.2 0 = m 0 ∧ v.2 1 = m 1 ∧
      v.2 8 = 1 ∧ 257 ≤ v.2 7 := by
    have z : 0 ≠ (m 7).toNat := by omega
    have o : 1 ≠ (m 7).toNat := by omega
    have d : 7 ≠ (m 7).toNat := by omega
    have u : 8 ≠ (m 7).toNat := by omega
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [FasterSVP.RAM.Instr.exec, Finsupp.update_apply, z, o, d, u, one, high] <;>
      (try split) <;> omega
  obtain ⟨whereTo, same0, same1, unit, dst⟩ := next
  have diff : (i.exec (e+r) m).1 - e = 6 ∨ 13 ≤ (i.exec (e+r) m).1 - e := by omega
  unfold cursor at *
  rw [same0, same1, unit, ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)] at h
  omega

private theorem cursor_step (h : cursor a L r m)
    (hit : (Parse.Dynamic.image e)[r]? = some i) :
    cursor a L ((i.exec (e+r) m).1 - e) (i.exec (e+r) m).2 := by
  rw [split] at hit
  by_cases lt : r < 13
  · rw [List.getElem?_append_left (show r < (front e).length from lt)] at hit
    exact front_step h lt hit
  · rw [List.getElem?_append_right (show (front e).length ≤ r by exact Nat.le_of_not_lt lt)] at hit
    exact rest_step h (by omega) (List.mem_of_getElem? hit)

private theorem load_pc (hit : (Parse.Dynamic.image e)[r]? = some (.load 2 1)) : r = 9 := by
  rw [split] at hit
  by_cases lt : r < 13
  · rw [List.getElem?_append_left (show r < (front e).length from lt)] at hit
    interval_cases r <;> simp [front] at hit ⊢
  · rw [List.getElem?_append_right (show (front e).length ≤ r by exact Nat.le_of_not_lt lt)] at hit
    have := List.mem_of_getElem? hit
    simp [rest] at this

private theorem cursor_prefix (placed : At P s.pc (Parse.Dynamic.image s.pc))
    (live : s.halted = false) (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length)
    (dst : s.mem 7 = ↑d) (lo : 257 ≤ d)
    (p : Parse.Dynamic.Returned P s d a F xs fs tail j v)
    (le : k ≤ j) {u : State} (hu : u ∈ (run P k s).support) :
    cursor a xs.length (u.pc - s.pc) u.mem := by
  induction k generalizing u with
  | zero =>
    obtain rfl : u = s := (PMF.mem_support_pure_iff ..).mp hu
    simp [cursor, dst, len, ptr, lo, add_comm]
  | succ k ih =>
    rw [run_add] at hu
    obtain ⟨x, hx, move⟩ := (PMF.mem_support_bind_iff ..).mp hu
    rw [run_one] at move
    have xl := (p.prefix_bounds (show k ≤ j by omega) hx).1
    obtain ⟨low, high⟩ := confined p.steps live placed le hx
    obtain ⟨r, pos⟩ := Nat.exists_eq_add_of_le low
    have fit : r < (Parse.Dynamic.image s.pc).length := by
      rw [Parse.Dynamic.image_length]
      rw [Parse.Dynamic.text_size] at high
      omega
    let op := (Parse.Dynamic.image s.pc)[r]
    have fetch : P[x.pc]? = some op := by
      rw [pos, placed _ fit, List.getElem?_eq_getElem fit]
    have clean : (Parse.Dynamic.image s.pc).all (fun i =>
        match i with | .halt | .randBit _ => false | _ => true) = true := rfl
    have good := List.all_eq_true.mp clean op (List.getElem_mem fit)
    have nh : op ≠ .halt := by intro eq; rw [eq] at good; contradiction
    have det : ∀ a, op ≠ .randBit a := by intro a eq; rw [eq] at good; contradiction
    rw [step_deterministic P x op xl fetch nh det, PMF.mem_support_pure_iff] at move
    subst u
    have cur := ih (by omega) hx
    rw [pos, Nat.add_sub_cancel_left] at cur
    change cursor a xs.length ((op.exec x.pc x.mem).1 - s.pc) (op.exec x.pc x.mem).2
    rw [pos]
    exact cursor_step cur (List.getElem?_eq_getElem fit)

/-- Every dynamic load uses a positive counter, an in-range pointer, and
a cursor strictly before the end of the original slice. -/
theorem load_bound (placed : At P s.pc (Parse.Dynamic.image s.pc))
    (live : s.halted = false) (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length)
    (dst : s.mem 7 = ↑d) (lo : 257 ≤ d)
    (p : Parse.Dynamic.Returned P s d a F xs fs tail j v)
    (lt : k < j) {u : State} (hu : u ∈ (run P k s).support)
    (hit : P[u.pc]? = some (.load 2 1)) :
    0 < u.mem 0 ∧ a ≤ (u.mem 1).toNat ∧ (u.mem 1).toNat < a + xs.length := by
  have inv := cursor_prefix placed live ptr len dst lo p lt.le hu
  obtain ⟨low, high⟩ := confined p.steps live placed lt hu
  obtain ⟨r, pos⟩ := Nat.exists_eq_add_of_le low
  rw [Parse.Dynamic.text_size] at high
  rw [pos, placed r (by rw [Parse.Dynamic.image_length]; omega)] at hit
  rw [pos, Nat.add_sub_cancel_left, load_pc hit] at inv
  simp [cursor] at inv
  omega

/-- The two controls used by a physical store and the following increment. -/
theorem store_controls (placed : At P s.pc (Parse.Dynamic.image s.pc))
    (live : s.halted = false) (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length)
    (dst : s.mem 7 = ↑d) (lo : 257 ≤ d)
    (p : Parse.Dynamic.Returned P s d a F xs fs tail j v)
    (le : k ≤ j) {u : State} (hu : u ∈ (run P k s).support) :
    257 ≤ u.mem 7 ∧ (4 ≤ u.pc - s.pc → u.mem 8 = 1) := by
  have h := cursor_prefix placed live ptr len dst lo p le hu
  exact ⟨h.1, h.2.1⟩

#print axioms store_controls
#print axioms load_bound

end CVPRelease.Decode
