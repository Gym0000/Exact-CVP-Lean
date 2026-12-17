/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.SignedProgram

/-!
# Reading a signed field of variable length

The caller supplies the address and the number of magnitude bits. The
program consumes the most significant bit first, followed by one sign bit.
It touches only the first six registers and returns at the next instruction.
-/

@[expose] public section

namespace CVPBase.SignedField
open CVPMachine.Algorithm CVPBase.RAM CVPBase.SignedProgram

/-- A sequence of magnitude bits followed by a sign, at the given address. -/
def Tags (m : Memory) (a : ℕ) (ds : List Bool) (neg : Bool) : Prop :=
  (∀ j : Fin ds.length, m (a + j.val) = if ds[j] then 2 else 1) ∧
    m (a + ds.length) = if neg then 2 else 1

/-- Read the digits from the current accumulator, then apply the sign. -/
def value (z : ℤ) (ds : List Bool) (neg : Bool) : ℤ :=
  let mag := ds.foldl (fun x b => 2 * x + val b) z
  if neg then -mag else mag

/-- The count in register 4 excludes the trailing sign. Register 1 is the cursor.
Registers 0, 2, 3 and 5 need no initialization by the caller. -/
def code (e : ℕ) : Program :=
  ([.const 0 0, .const 5 1, .jmpPos 4 (e + 4), .jmpPos 5 (e + 12)] : Program) ++
  (digit 0 ++ (([.sub 4 4 5, .jmpPos 5 (e + 2)] : Program) ++ sign 0))

/-- The code is independent of the digit count. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 19 := rfl

variable {P : Program} {e w a : ℕ} {m : Memory} {ds : List Bool} {neg : Bool} {z : ℤ}

/-- A path that writes only the scratch bank preserves the whole field. -/
theorem Tags.keep {cap r p q k : ℕ} {u : Memory} (tags : Tags m a ds neg)
    (path : Path P cap r p m q u k) (sep : cap ≤ a) : Tags u a ds neg :=
  ⟨fun j => (path.frame (by omega)).trans (tags.1 j), (path.frame (by omega)).trans tags.2⟩

private theorem tail {b : Bool} (tags : Tags m a (b :: ds) neg) :
    Tags m (a + 1) ds neg := by
  constructor
  · intro j
    simpa [Nat.add_assoc, Nat.add_comm 1] using tags.1 j.succ
  · simpa [Nat.add_assoc, Nat.add_comm 1] using tags.2

private theorem digit_width (z : ℤ) (b : Bool) : bits (2 * z + val b) ≤ bits z + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h : z.natAbs < 2 ^ bits z := Nat.lt_size_self _
  unfold val
  split <;> omega

/-- Width assumptions for the remaining loop, including absolute jump targets. -/
structure Room (e w a : ℕ) (z : ℤ) (n : ℕ) : Prop where
  /-- All register indices cost at most three bits. -/
  regs : 3 ≤ w
  /-- Return address. -/
  pc : (e + 19).size ≤ w
  /-- Location of the sign. -/
  last : (a + n).size ≤ w
  /-- Each magnitude bit increases the accumulator width by at most one. -/
  acc : bits z + n ≤ w

private theorem jump (place : Structured.At P e (code e)) (i j : ℕ)
    (op : (code e)[i]? = some (.jmpPos 5 (e + j))) (hj : j ≤ 19)
    (pc : (e + 19).size ≤ w) (one : m 5 = 1) :
    Path P 6 (rate w) (e + i) m (e + j) m 1 := by
  have fetch := (place i (List.getElem?_eq_some_iff.mp op).choose).trans op
  refine .one fetch rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, one]
  · change 4 + (e + j).size + bits (m 5) ≤ _
    rw [one]
    change 4 + (e + j).size + 1 ≤ rate w
    have := (Nat.size_le_size (Nat.add_le_add_left hj e)).trans pc
    unfold rate; omega

/-- Execute a single digit, decrement the remaining count and jump back. -/
private theorem next (place : Structured.At P e (code e)) {b : Bool}
    (room : Room e w a z (ds.length + 1)) (ha : 6 ≤ a)
    (acc : m 0 = z) (ptr : m 1 = ↑a) (count : m 4 = ↑(ds.length + 1)) (one : m 5 = 1)
    (tags : Tags m a (b :: ds) neg) :
    ∃ r, Path P 6 (rate w) (e + 4) m (e + 2) r 8 ∧
      r 0 = 2 * z + val b ∧ r 1 = ↑(a + 1) ∧ r 4 = ↑ds.length ∧ r 5 = 1 ∧
      Tags r (a + 1) ds neg := by
  have dig : Structured.At P (e + 4) (digit 0) := place.right.left
  have hd : m a = if b then 2 else 1 := tags.1 ⟨0, by simp⟩
  have hw := room.regs
  have hz := room.acc
  have hc := (Nat.size_le_size (Nat.le_add_left (ds.length + 1) a)).trans room.last
  obtain ⟨u, path, val', cursor, frame⟩ := digit_path dig acc ptr hd
    (w := w) (by change 2 ≤ w; omega) ((Nat.size_le_size (Nat.le_add_right ..)).trans room.last)
    (by omega)
  have four := (frame 4 (by right; decide)).trans count
  have five := (frame 5 (by right; decide)).trans one
  let r := u.update 4 (↑ds.length)
  have dec : Path P 6 (rate w) (e + 10) u (e + 11) r 1 := by
    have fetch : P[e + 10]? = some (.sub 4 4 5) := place 10 (by simp)
    refine .one fetch rfl ?_ ?_
    · have eq : u 4 - u 5 = ↑ds.length := by rw [four, five]; omega
      simp only [CVPMachine.RAM.Instr.exec, eq, r]
    · change 10 + bits (u 4) + bits (u 5) ≤ _
      rw [four, five]
      change 10 + (ds.length + 1).size + 1 ≤ rate w
      unfold rate; omega
  have unit : r 5 = 1 := by simp [r, Finsupp.update_apply, five]
  have all := ((path.widen (by decide : 0 + 4 ≤ 6)).seq dec).seq
    (jump place 11 2 rfl (by decide) room.pc unit)
  refine ⟨r, all, ?_, ?_, by simp [r], unit, ?_⟩
  · simp [r, Finsupp.update_apply, val']
  · simp [r, Finsupp.update_apply, cursor]
  · exact tail (tags.keep all ha)

/-- Charge each digit and its loop control, then consume the trailing sign. -/
theorem loop (place : Structured.At P e (code e)) (room : Room e w a z ds.length) (ha : 6 ≤ a)
    (acc : m 0 = z) (ptr : m 1 = ↑a) (count : m 4 = ↑ds.length) (one : m 5 = 1)
    (tags : Tags m a ds neg) :
    ∃ r, Path P 6 (rate w) (e + 2) m (e + 19) r (9 * ds.length + 9) ∧
      r 0 = value z ds neg ∧ r 1 = ↑(a + ds.length + 1) := by
  have branch {m' : Memory} {k : ℕ} (hw : k.size ≤ w) (eq : m' 4 = ↑k) :
      Path P 6 (rate w) (e + 2) m' (if 0 < k then e + 4 else e + 3) m' 1 := by
    have fetch : P[e + 2]? = some (.jmpPos 4 (e + 4)) := place 2 (by simp)
    refine .one fetch rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, eq]
    · change 4 + (e + 4).size + bits (m' 4) ≤ _
      rw [eq]
      change 4 + (e + 4).size + k.size ≤ rate w
      have := (Nat.size_le_size (show e + 4 ≤ e + 19 by omega)).trans room.pc
      unfold rate; omega
  induction ds generalizing m a z with
  | nil =>
    have test : Path P 6 (rate w) (e + 2) m (e + 3) m 1 :=
      branch (k := 0) (Nat.zero_le _) count
    have signAt : Structured.At P (e + 12) (sign 0) := place.right.right.right
    have width : (0 + 3 : ℕ).size ≤ w := le_trans (by decide : (3 : ℕ).size ≤ 3) room.regs
    have tag : m a = if neg then 2 else 1 := tags.2
    obtain ⟨r, done, val', ptr', _⟩ := sign_path signAt acc ptr tag width room.last room.acc
    exact ⟨r, (test.seq (jump place 3 12 rfl (by decide) room.pc one)).seq
      (done.widen (by decide)), val', ptr'⟩
  | cons b ds ih =>
    have test : Path P 6 (rate w) (e + 2) m (e + 4) m 1 :=
      branch ((Nat.size_le_size (Nat.le_add_left _ a)).trans room.last) count
    obtain ⟨u, step, val', ptr', count', unit, rest⟩ :=
      next place room ha acc ptr count one tags
    have enough : Room e w (a + 1) (2 * z + val b) ds.length := by
      refine ⟨room.regs, room.pc, ?_, ?_⟩
      · rw [show a + 1 + ds.length = a + (b :: ds).length by simp; omega]
        exact room.last
      · have := room.acc
        have := digit_width z b
        simp only [List.length_cons] at *
        omega
    obtain ⟨r, finish, result, cursor⟩ := ih enough (by omega) val' ptr' count' unit rest
    rw [List.length_cons, show 9 * (ds.length + 1) + 9 = 9 + (9 * ds.length + 9) by omega]
    refine ⟨r, (test.seq step).seq finish, result, ?_⟩
    rw [cursor, show a + 1 + ds.length = a + (ds.length + 1) by omega]

end CVPBase.SignedField
