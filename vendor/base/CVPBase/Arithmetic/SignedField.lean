/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.SignedLoop
public import CVPBase.RAM.Relocate

/-!
# A signed field in a protected input stream

A record reader supplies a cursor and the magnitude length. The charge
depends on that local length and the bit widths of addresses and code.
The next field may start at the returned cursor.
-/

@[expose] public section

namespace CVPBase.SignedField
open CVPMachine.Algorithm CVPBase.RAM CVPBase.SignedProgram

/-- Width for a single field. Only the magnitude length appears outside
the address and code widths. -/
def width (e a k : ℕ) := 3 + (e + 19).size + (a + k).size + k

/-- Every digit takes nine instructions. Initialization, the final test,
exit jump and sign cost eleven instructions in total. -/
def steps (k : ℕ) := 9 * k + 11

variable {P : Program} {e a : ℕ} {m : Memory} {ds : List Bool} {neg : Bool}

/-- Locate an arbitrary signed field in a buffer with a prefix and suffix.
Its position is relative to the protected copy. -/
theorem tags_of_saved (pre post : List Bool)
    (saved : Relocate.Saved (pre ++ (ds ++ neg :: post)) m) :
    Tags m (Relocate.base (pre ++ (ds ++ neg :: post)).length + pre.length) ds neg := by
  let xs := pre ++ (ds ++ neg :: post)
  have atBit (j : ℕ) (hj : j < (ds ++ neg :: post).length) :
      m (Relocate.base xs.length + pre.length + j) =
        if (ds ++ neg :: post)[j] then 2 else 1 := by
    have hi : pre.length + j < xs.length := by
      unfold xs
      rw [List.length_append]
      omega
    rw [Nat.add_assoc, saved.tag ⟨pre.length + j, hi⟩]
    simp [List.getElem_append_right]
  constructor
  · intro i
    have hi := i.isLt
    have eq := atBit i.val (by simp; omega)
    rw [List.getElem_append_left hi] at eq
    exact eq
  · simpa [xs, List.getElem_append_right] using atBit ds.length (by simp)

/-- Execute the field reader at a given location and return the next cursor.
The field may have zero magnitude bits. Both signs of zero give zero. -/
theorem path_run (place : Structured.At P e (code e)) (ha : 6 ≤ a)
    (ptr : m 1 = ↑a) (count : m 4 = ↑ds.length) (tags : Tags m a ds neg) :
    ∃ r, Path P 6 (rate (width e a ds.length)) e m (e + 19) r (steps ds.length) ∧
      r 0 = value 0 ds neg ∧ r 1 = ↑(a + ds.length + 1) := by
  let w := width e a ds.length
  let u := m.update 0 0
  let v := u.update 5 1
  have zero : Path P 6 (rate w) e m (e + 1) u 1 := by
    have fetch : P[e]? = some (.const 0 0) := place 0 (by simp)
    refine .one fetch rfl rfl ?_
    change 1 ≤ rate w
    unfold rate; omega
  have unit : Path P 6 (rate w) (e + 1) u (e + 2) v 1 := by
    have fetch : P[e + 1]? = some (.const 5 1) := place 1 (by simp)
    refine .one fetch rfl rfl ?_
    change 5 ≤ rate w
    unfold rate; omega
  have init := zero.seq unit
  have room : Room e w a 0 ds.length := by
    have : bits 0 = 0 := rfl
    constructor <;> unfold w width <;> omega
  obtain ⟨r, rest, val', cursor⟩ := loop place room ha
    (by simp [v, u, Finsupp.update_apply]) (by simp [v, u, Finsupp.update_apply, ptr])
    (by simp [v, u, Finsupp.update_apply, count]) (by simp [v]) (tags.keep init ha)
  rw [show steps ds.length = 2 + (9 * ds.length + 9) by unfold steps; omega]
  exact ⟨r, init.seq rest, val', cursor⟩

/-- A live caller receives the exact integer and the address of the next
field, with every cell from address six onwards unchanged. -/
theorem embedded {s : State} (place : Structured.At P s.pc (code s.pc)) (live : s.halted = false)
    (well : WellFormed s) (ha : 6 ≤ a) (ptr : s.mem 1 = ↑a)
    (count : s.mem 4 = ↑ds.length) (tags : Tags s.mem a ds neg) :
    ∃ t, run P (steps ds.length) s = PMF.pure t ∧ t.pc = s.pc + 19 ∧ t.halted = false ∧
      t.mem 0 = value 0 ds neg ∧ t.mem 1 = ↑(a + ds.length + 1) ∧
      (∀ j, 6 ≤ j → t.mem j = s.mem j) ∧
      t.time ≤ s.time + steps ds.length * rate (width s.pc a ds.length) ∧
      t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  obtain ⟨m, path, result, cursor⟩ := path_run place ha ptr count tags
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq s rfl rfl live
  refine ⟨t, law, pc, halt, by rw [mem, result], by rw [mem, cursor], ?_, time, ?_⟩
  · intro j hj
    rw [mem]; exact path.frame hj
  · exact peak_le_initial_plus_twice_elapsed P _ s t well (by rw [law]; simp)

end CVPBase.SignedField
