/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.RowsStep

/-!
# Summing squared residuals over a rectangular matrix

For a nonnegative accumulator, the sum of that accumulator and the remaining
squares stays constant. A bound on the final integer score therefore bounds
every intermediate addition. This avoids accumulating a bit of slack per row.
-/

@[expose] public section

namespace CVPBase.Distance.Rows

open CVPMachine.Algorithm CVPBase.RAM

variable {P : Program} {e w m n g v : ℕ} {l : Layout} {s : ℤ}
  {mem : Memory} {z : Fin n → ℤ}

/-- Magnitude width is monotone on nonnegative integers. -/
private theorem bits_of_le {x y : ℤ} (hx : 0 ≤ x) (h : x ≤ y) :
    bits x ≤ bits y := by
  apply Nat.size_le_size
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs, abs_of_nonneg hx, abs_of_nonneg (hx.trans h)] using h

/-- The same body serves zero, one or many rows. The final test and return
jump cost two steps even when the matrix has no rows. -/
theorem loop_path (place : Structured.At P e (code e))
    {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
    (h : Ready mem l m n s) (d : Data mem l A u z) (f : Bounds l m n e g v w)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : ∀ i, bits (u i) ≤ g)
    (hs : 0 ≤ s) (bound : bits (s + intSquared A u z) ≤ w) :
    ∃ out, Path P 17 (Row.rate w) (e + 3) mem (e + 28) out (m * (9 * n + 16) + 2) ∧
      out 14 = s + intSquared A u z := by
  induction m generalizing mem l s with
  | zero =>
    have test : Path P 17 (Row.rate w) (e + 3) mem (e + 4) mem 1 := branch place h f
    have donePath := jump place 4 28 rfl le_rfl h.one f.jump
    exact ⟨mem, by simpa using test.seq donePath, by simp [intSquared, h.total]⟩
  | succ m ih =>
    let B := fun i : Fin m => A i.succ
    let t := fun i : Fin m => u i.succ
    let x := ((∑ j, A 0 j * z j) - u 0) ^ 2
    have split : intSquared A u z = x + intSquared B t z := Fin.sum_univ_succ _
    have tailNonneg := intSquared_nonneg B t z
    have hx : 0 ≤ x := sq_nonneg _
    rw [split, ← add_assoc] at bound
    have accSize : bits s ≤ w :=
      (bits_of_le hs (by omega : s ≤ s + x + intSquared B t z)).trans bound
    have valSize : bits x ≤ w :=
      (bits_of_le hx (by omega : x ≤ s + x + intSquared B t z)).trans bound
    obtain ⟨mid, call, ready, value⟩ := evaluate place h d f (ha 0) hz (hu 0)
    obtain ⟨r, step, next⟩ := advance place ready f value accSize valSize
    have first := call.seq step
    obtain ⟨out, rest, result⟩ := ih next (d.keep first).next f.next
      (fun i => ha i.succ) (fun i => hu i.succ) (add_nonneg hs hx) bound
    refine ⟨out, ?_, ?_⟩
    · rw [Nat.succ_mul, show m * (9 * n + 16) + (9 * n + 16) + 2 =
          (9 * n + 11 + 5) + (m * (9 * n + 16) + 2) by omega]
      exact first.seq rest
    · rw [split, ← add_assoc]
      exact result

/-- Exact running length of the fragment, including setup and the final two jumps. -/
def steps (m n : ℕ) := m * (9 * n + 16) + 5

/-- Actual path of a matrix call with all data and the six address and shape
parameters already installed. It returns to the instruction after the fragment. -/
theorem path_run (place : Structured.At P e (code e))
    {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ} (h : Header mem l m n) (d : Data mem l A u z)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : ∀ i, bits (u i) ≤ g) :
    ∃ out, Path P 17 (Row.rate (width e l m n g v)) e mem (e + 28) out (steps m n) ∧
      out 14 = intSquared A u z := by
  let w := width e l m n g v
  have size : bits (0 + intSquared A u z) ≤ w := by
    rw [zero_add]
    exact (intSquared_size A u z ha hu hz).trans (Nat.le_add_left ..)
  obtain ⟨r, setup, inv⟩ := start place h w
  obtain ⟨out, path, value⟩ := loop_path place inv (d.keep setup) (bounds e l m n g v)
    ha hz hu le_rfl size
  refine ⟨out, ?_, by simpa only [zero_add] using value⟩
  unfold steps
  rw [show m * (9 * n + 16) + 5 = 3 + (m * (9 * n + 16) + 2) by omega]
  exact setup.seq path

/-- Act on the caller's running state. The time bound includes all
address, control and multiplication costs and the peak includes live inputs. -/
theorem embedded {r : State} (place : Structured.At P r.pc (code r.pc))
    (live : r.halted = false) (well : WellFormed r)
    {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ} (h : Header r.mem l m n) (d : Data r.mem l A u z)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : ∀ i, bits (u i) ≤ g) :
    ∃ t, run P (steps m n) r = PMF.pure t ∧ t.pc = r.pc + 28 ∧ t.halted = false ∧
      t.mem 14 = intSquared A u z ∧ (∀ i, 17 ≤ i → t.mem i = r.mem i) ∧
      t.time ≤ r.time + steps m n * Row.rate (width r.pc l m n g v) ∧
      t.peak ≤ r.peak + 2 * (t.time - r.time) := by
  obtain ⟨out, path, value⟩ := path_run place h d ha hz hu
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq r rfl rfl live
  refine ⟨t, law, pc, halt, by rw [mem, value], ?_, time, ?_⟩
  · intro i hi
    rw [mem]
    exact path.frame hi
  · exact peak_le_initial_plus_twice_elapsed P _ r t well (by rw [law]; simp)

end CVPBase.Distance.Rows
