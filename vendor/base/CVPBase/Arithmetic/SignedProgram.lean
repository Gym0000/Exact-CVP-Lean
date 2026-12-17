/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.Path
public import CVPBase.RAM.Compat

/-!
# Reading tagged magnitude and sign bits

Four consecutive registers starting at r hold the accumulator, cursor and
two scratch cells. Each fragment reads one tagged input cell and advances
the cursor. Magnitude bits are consumed most significant first. The final
bit selects negation, including the case of a zero magnitude. No length
field, global register placement or mandatory record size is assumed.
-/

@[expose] public section

namespace CVPBase.SignedProgram
open CVPMachine.Algorithm CVPBase.RAM

/-- Read one tagged bit, subtract its tag and advance the cursor. -/
def readBit (r : ℕ) : Program :=
  [.load (r + 2) (r + 1), .const (r + 3) 1,
    .sub (r + 2) (r + 2) (r + 3), .add (r + 1) (r + 1) (r + 3)]

/-- Append a magnitude bit by doubling the accumulator and adding the bit. -/
def digit (r : ℕ) : Program := readBit r ++ [.add r r r, .add r r (r + 2)]

/-- Apply a trailing sign bit, with true selecting negation. -/
def sign (r : ℕ) : Program :=
  readBit r ++ [.add (r + 2) (r + 2) (r + 2), .sub (r + 2) (r + 3) (r + 2), .mul r r (r + 2)]

/-- Per-instruction charge bound for a digit or sign operation. -/
def rate (w : ℕ) := 6 + 5 * w

/-- Interpret a bit as the integer zero or one. -/
def val (b : Bool) : ℤ := if b then 1 else 0

/-- Addresses outside the four consecutive working registers. -/
def Outside (r a : ℕ) : Prop := a < r ∨ r + 4 ≤ a

variable {P : Program} {e r a w : ℕ} {m : Memory} {b : Bool} {z : ℤ}

private theorem read_path (place : Structured.At P e (readBit r)) (ptr : m (r + 1) = ↑a)
    (tag : m a = if b then 2 else 1) (hr : (r + 3).size ≤ w) (ha : a.size ≤ w) :
    ∃ u, Path P (r + 4) (rate w) e m (e + 4) u 4 ∧ u r = m r ∧ u (r + 1) = ↑(a + 1) ∧
      u (r + 2) = val b ∧ u (r + 3) = 1 ∧ ∀ j, Outside r j → u j = m j := by
  let u := m.update (r + 2) (if b then 2 else 1)
  let v := u.update (r + 3) 1
  let t := v.update (r + 2) (val b)
  let out := t.update (r + 1) (↑(a + 1))
  have h₁ := (Nat.size_le_size (show r + 1 ≤ r + 3 by omega)).trans hr
  have h₂ := (Nat.size_le_size (show r + 2 ≤ r + 3 by omega)).trans hr
  have p : Path P (r + 4) (rate w) e m (e + 1) u 1 := by
    have f : P[e]? = some (.load (r + 2) (r + 1)) := place 0 (by simp [readBit])
    refine .one f (by simp [permitted]) ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ptr, tag, u]
    · change 1 + (r + 2).size + (r + 1).size + bits (m (r + 1)) + bits (m (m (r + 1)).toNat) ≤ _
      rw [ptr, Int.toNat_natCast, tag]
      have ht : bits (if b then 2 else 1) ≤ 2 := by cases b <;> decide
      change 1 + (r + 2).size + (r + 1).size + a.size + _ ≤ 6 + 5 * w
      omega
  have q : Path P (r + 4) (rate w) (e + 1) u (e + 2) v 1 := by
    have f : P[e + 1]? = some (.const (r + 3) 1) := place 1 (by simp [readBit])
    refine .one f (by simp [permitted]) rfl ?_
    change 1 + (r + 3).size + 1 ≤ 6 + 5 * w
    omega
  have v₂ : v (r + 2) = if b then 2 else 1 := by simp [v, u, Finsupp.update_apply]
  have v₃ : v (r + 3) = 1 := by simp [v]
  have d : Path P (r + 4) (rate w) (e + 2) v (e + 3) t 1 := by
    have f : P[e + 2]? = some (.sub (r + 2) (r + 2) (r + 3)) := place 2 (by simp [readBit])
    refine .one f (by simp [permitted]) ?_ ?_
    · cases b <;> simp [CVPMachine.RAM.Instr.exec, v₂, v₃, t, val]
    · change 1 + (r + 2).size + (r + 2).size + (r + 3).size +
        bits (v (r + 2)) + bits (v (r + 3)) ≤ _
      have ht : bits (v (r + 2)) ≤ 2 := by rw [v₂]; cases b <;> decide
      rw [v₃]
      change _ + 1 ≤ 6 + 5 * w
      omega
  have t₁ : t (r + 1) = ↑a := by simp [t, v, u, Finsupp.update_apply, ptr]
  have t₃ : t (r + 3) = 1 := by simp [t, Finsupp.update_apply, v₃]
  have i : Path P (r + 4) (rate w) (e + 3) t (e + 4) out 1 := by
    have f : P[e + 3]? = some (.add (r + 1) (r + 1) (r + 3)) := place 3 (by simp [readBit])
    refine .one f (by simp [permitted]) ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, t₁, t₃, out]
    · change 1 + (r + 1).size + (r + 1).size + (r + 3).size +
        bits (t (r + 1)) + bits (t (r + 3)) ≤ _
      rw [t₁, t₃]
      change 1 + (r + 1).size + (r + 1).size + (r + 3).size + a.size + 1 ≤ 6 + 5 * w
      omega
  refine ⟨out, ((p.seq q).seq d).seq i, ?_, ?_, ?_, ?_, ?_⟩
  · simp [out, t, v, u, Finsupp.update_apply]
  · simp [out]
  · simp [out, t, Finsupp.update_apply]
  · simp [out, Finsupp.update_apply, t₃]
  · intro j hj
    unfold Outside at hj
    simp [out, t, v, u, Finsupp.update_apply, show j ≠ r + 1 by omega,
      show j ≠ r + 2 by omega, show j ≠ r + 3 by omega]

/-- One magnitude bit. The path includes the indirect load and untagging. -/
theorem digit_path (place : Structured.At P e (digit r)) (acc : m r = z)
    (ptr : m (r + 1) = ↑a) (tag : m a = if b then 2 else 1)
    (hr : (r + 3).size ≤ w) (ha : a.size ≤ w) (hz : bits z ≤ w) :
    ∃ u, Path P (r + 4) (rate w) e m (e + 6) u 6 ∧ u r = 2 * z + val b ∧
      u (r + 1) = ↑(a + 1) ∧ ∀ j, Outside r j → u j = m j := by
  unfold digit at place
  obtain ⟨u, p, hu, nxt, bit, _, frame⟩ := read_path place.left ptr tag hr ha
  have uz := hu.trans acc
  have h₀ := (Nat.size_le_size (show r ≤ r + 3 by omega)).trans hr
  have h₂ := (Nat.size_le_size (show r + 2 ≤ r + 3 by omega)).trans hr
  let v := u.update r (z + z)
  have q : Path P (r + 4) (rate w) (e + 4) u (e + 5) v 1 := by
    have f : P[e + 4]? = some (.add r r r) := place.right 0 (by simp)
    refine .one f (by simp [permitted]) ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, uz, v]
    · change 1 + r.size + r.size + r.size + bits (u r) + bits (u r) ≤ 6 + 5 * w
      rw [uz]
      omega
  have vz : v r = z + z := by simp [v]
  have vb : v (r + 2) = val b := by simp [v, Finsupp.update_apply, bit]
  let out := v.update r (2 * z + val b)
  have d : Path P (r + 4) (rate w) (e + 5) v (e + 6) out 1 := by
    have f : P[e + 5]? = some (.add r r (r + 2)) := place.right 1 (by simp)
    refine .one f (by simp [permitted]) ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, vz, vb, out, two_mul]
    · change 1 + r.size + r.size + (r + 2).size + bits (v r) + bits (v (r + 2)) ≤ 6 + 5 * w
      have hbit : bits (val b) ≤ 1 := by cases b <;> decide
      have hsum : bits (z + z) ≤ w + 1 := by
        apply Nat.size_le.mpr
        rw [pow_succ]
        have h : z.natAbs < 2 ^ w := Nat.size_le.mp hz
        have := Int.natAbs_add_le z z
        omega
      rw [vz, vb]
      omega
  refine ⟨out, (p.seq q).seq d, by simp [out], ?_, ?_⟩
  · simp [out, v, Finsupp.update_apply, nxt]
  · intro j hj
    have ne : j ≠ r := by unfold Outside at hj; omega
    simp [out, v, Finsupp.update_apply, ne, frame j hj]

/-- The sign multiplier is 1 − 2b. Its width is one, so multiplication is
linear in the accumulator width under the RAM's product charge. -/
theorem sign_path (place : Structured.At P e (sign r)) (acc : m r = z)
    (ptr : m (r + 1) = ↑a) (tag : m a = if b then 2 else 1)
    (hr : (r + 3).size ≤ w) (ha : a.size ≤ w) (hz : bits z ≤ w) :
    ∃ u, Path P (r + 4) (rate w) e m (e + 7) u 7 ∧ u r = (if b then -z else z) ∧
      u (r + 1) = ↑(a + 1) ∧ ∀ j, Outside r j → u j = m j := by
  unfold sign at place
  obtain ⟨u, p, hu, nxt, bit, one, frame⟩ := read_path place.left ptr tag hr ha
  have h₀ := (Nat.size_le_size (show r ≤ r + 3 by omega)).trans hr
  have h₂ := (Nat.size_le_size (show r + 2 ≤ r + 3 by omega)).trans hr
  let v := u.update (r + 2) (val b + val b)
  have q : Path P (r + 4) (rate w) (e + 4) u (e + 5) v 1 := by
    have f : P[e + 4]? = some (.add (r + 2) (r + 2) (r + 2)) := place.right 0 (by simp)
    refine .one f (by simp [permitted]) ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, bit, v]
    · change 1 + (r + 2).size + (r + 2).size + (r + 2).size +
        bits (u (r + 2)) + bits (u (r + 2)) ≤ 6 + 5 * w
      rw [bit]
      have hb : bits (val b) ≤ 1 := by cases b <;> decide
      omega
  have v₃ : v (r + 3) = 1 := by simp [v, Finsupp.update_apply, one]
  have v₂ : v (r + 2) = val b + val b := by simp [v]
  let t := v.update (r + 2) (if b then -1 else 1)
  have d : Path P (r + 4) (rate w) (e + 5) v (e + 6) t 1 := by
    have f : P[e + 5]? = some (.sub (r + 2) (r + 3) (r + 2)) := place.right 1 (by simp)
    refine .one f (by simp [permitted]) ?_ ?_
    · cases b <;> simp [CVPMachine.RAM.Instr.exec, v₂, v₃, t, val]
    · change 1 + (r + 2).size + (r + 3).size + (r + 2).size +
        bits (v (r + 3)) + bits (v (r + 2)) ≤ 6 + 5 * w
      have hv : bits (v (r + 2)) ≤ 2 := by rw [v₂]; cases b <;> decide
      rw [v₃]
      change 1 + (r + 2).size + (r + 3).size + (r + 2).size + 1 + _ ≤ _
      omega
  have tz : t r = z := by simp [t, v, Finsupp.update_apply, hu, acc]
  have tb : t (r + 2) = if b then -1 else 1 := by simp [t]
  let out := t.update r (if b then -z else z)
  have fmul : Path P (r + 4) (rate w) (e + 6) t (e + 7) out 1 := by
    have f : P[e + 6]? = some (.mul r r (r + 2)) := place.right 2 (by simp)
    refine .one f (by simp [permitted]) ?_ ?_
    · cases b <;> simp [CVPMachine.RAM.Instr.exec, tz, tb, out]
    · change 1 + r.size + r.size + (r + 2).size +
        (bits (t r) + 1) * (bits (t (r + 2)) + 1) ≤ 6 + 5 * w
      have hs : bits (t (r + 2)) = 1 := by rw [tb]; cases b <;> decide
      rw [tz, hs]
      omega
  refine ⟨out, ((p.seq q).seq d).seq fmul, by simp [out], ?_, ?_⟩
  · simp [out, t, v, Finsupp.update_apply, nxt]
  · intro j hj
    have ne : j ≠ r := by unfold Outside at hj; omega
    have ne' : j ≠ r + 2 := by unfold Outside at hj; omega
    simp [out, t, v, Finsupp.update_apply, ne, ne', frame j hj]

/-- Consume the last magnitude bit and a trailing sign in any input window.
The two input cells agree with the original loadBits image. Other cells may
already contain caller data. Both cells must be outside the four registers. -/
theorem embedded {s : State} (place : Structured.At P s.pc (digit r ++ sign r))
    (live : s.halted = false) (well : WellFormed s) (x : List Bool) (i : ℕ)
    (hi : i + 1 < x.length) (acc : s.mem r = z) (ptr : s.mem (r + 1) = ↑(1 + i))
    (data : ∀ j, i ≤ j → j ≤ i + 1 →
      Outside r (1 + j) ∧ s.mem (1 + j) = loadBits x (1 + j))
    (hr : (r + 3).size ≤ w) (ha : (1 + i + 1).size ≤ w) (hz : bits z + 1 ≤ w) :
    let mag := 2 * z + val x[i]
    ∃ t, run P 13 s = PMF.pure t ∧ t.pc = s.pc + 13 ∧ t.halted = false ∧
      t.mem r = (if x[i + 1] then -mag else mag) ∧ t.mem (r + 1) = ↑(1 + i + 2) ∧
      (∀ j, Outside r j → t.mem j = s.mem j) ∧
      t.time ≤ s.time + 13 * rate w ∧ t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  intro mag
  have tag₁ := (data i le_rfl (by omega)).2.trans (loadBits_bit x ⟨i, by omega⟩)
  obtain ⟨u, p, hu, next, frame⟩ := digit_path place.left acc ptr tag₁ hr
    ((Nat.size_le_size (Nat.le_succ _)).trans ha) (by omega)
  have second := data (i + 1) (by omega) le_rfl
  have tag₂ := (frame _ second.1).trans (second.2.trans (loadBits_bit x ⟨i + 1, hi⟩))
  have hmag : bits mag ≤ w := by
    have h : z.natAbs < 2 ^ (w - 1) := Nat.size_le.mp (show bits z ≤ w - 1 by omega)
    apply Nat.size_le.mpr
    rw [show w = w - 1 + 1 by omega, pow_succ]
    unfold mag val
    split <;> omega
  obtain ⟨v, q, hv, fin, keep⟩ := sign_path place.right hu next tag₂ hr ha hmag
  obtain ⟨t, law, pc, mem, active, time⟩ := (p.seq q).run_eq s rfl rfl live
  have peak := peak_le_initial_plus_twice_elapsed P 13 s t well (by rw [law]; simp)
  refine ⟨t, law, pc, active, ?_, ?_, ?_, time, peak⟩
  · rw [mem]; exact hv
  · rw [mem]; exact fin
  · intro j hj
    rw [mem, keep j hj, frame j hj]

end CVPBase.SignedProgram
