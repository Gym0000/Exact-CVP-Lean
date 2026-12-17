/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchSelect

/-!
# Stable selection for preprocessed rational matrices

The fixed program starts from a cleared matrix, a cleared target, a
nonempty array of signed coefficient vectors and a small control block.
The caller supplies space for the scores but no score values. The final
index is an occurrence in the original array. Its coefficient cells are
still resident and the caller can read them using that index.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.Distance CVPBase.RAM

/-- Closed host, including the halt after index recovery. -/
def host : Program := code 0 ++ [.halt]

/-- The same 65 instructions work for every matrix and candidate count. -/
@[simp] theorem host_length : host.length = 65 := rfl

/-- With N candidates the step budget is linear in N, even for empty matrices. -/
theorem steps_eq (m n N : ℕ) : steps m n N = N * (m * (9 * n + 16) + 26) + 8 := by
  unfold steps perCandidate Rows.steps
  simp only [Nat.add_assoc]

variable {m n base g v : ℕ} {mem : Memory} {l : Rows.Layout}
  {x : Fin n → ℤ} {xs : List (Fin n → ℤ)}

/-- Arrays with a shared positive scale equal to the product of input
denominators. This is a representation predicate, not a preprocessing operation. -/
def Cleared (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (memory : Memory)
    (layout : Rows.Layout) (tableBase : ℕ) (zs : List (Fin n → ℤ)) : Prop :=
  let d := denominator B t
  Data memory layout (tableBase + zs.length)
    (fun i j => clear d (B i j)) (fun i => clear d (t i)) zs

/-- The return address of the embedded fragment, independent of its internal split. -/
def returnPC (entry : ℕ) : ℕ := entry + (code entry).length

/-- The actual index computed by the stable scan of the integer keys. -/
def winner (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (x : Fin n → ℤ)
    (xs : List (Fin n → ℤ)) : ℕ := (firstMin (key B t x) (xs.map (key B t))).1

/-- Observable registers and arrays at return, before the caller executes its next instruction. -/
structure Returned (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (x : Fin n → ℤ)
    (xs : List (Fin n → ℤ)) (l : Rows.Layout) (base : ℕ) (r : Memory) (z : Fin n → ℤ) : Prop where
  /-- Original zero-based occurrence, as a signed register value. -/
  index : r 3 = ↑(winner B t x xs)
  /-- Exact integer score of that occurrence. -/
  score : r 2 = key B t z
  /-- The table now contains every score in input order. -/
  scores : Program.ScoresAt r base ((x :: xs).map (key B t))
  /-- The signed register indexes a real record. -/
  found : (x :: xs)[(r 3).toNat]? = some z
  /-- Ties retain the earliest occurrence in the rational metric. -/
  first : FirstAt (squared B t) (x :: xs) (r 3).toNat
  /-- The original coefficient cells still hold the selected occurrence. -/
  coeff : ∀ j : Fin n, r (l.coeff + (r 3).toNat * n + j.val) = z j
  /-- The table base survives the scan. -/
  baseReg : r 26 = ↑base
  /-- The original record count survives the scan. -/
  countReg : r 27 = ↑(x :: xs).length

variable {P : Program} {e : ℕ}

/-- A composable path with charges based on the resident integer widths. The path's
frame preserves all cells from the end of the table onward. Old scores are unrestricted. -/
theorem path_rational_resident (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (place : Structured.At P e (code e))
    (h : Header mem l m n base (x :: xs).length) (d : Cleared B t mem l base (x :: xs))
    (matrix : ∀ i j, bits (clear (denominator B t) (B i j)) ≤ g)
    (target : ∀ i, bits (clear (denominator B t) (t i)) ≤ g)
    (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    ∃ r k z, k ≤ steps m n N ∧
      Path P (base + N) (Row.rate (width e l m n base N g v)) e mem (returnPC e) r k ∧
      Returned B t x xs l base r z := by
  unfold Cleared at d
  dsimp only at d
  obtain ⟨r, k, hk, path, table, val, idx, addr, count⟩ :=
    path_run_with_registers place h d matrix coeff target
  have found := (firstMin_spec (key B t x) (xs.map (key B t))).1
  rw [← List.map_cons, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨z, hz, eq⟩ := found
  have hi : r 3 = ↑(winner B t x xs) := idx
  refine ⟨r, k, z, hk, path, hi, val.trans eq.symm, table, ?_, ?_, ?_, addr, count⟩
  · rw [hi, Int.toNat_natCast]
    exact hz
  · rw [hi, Int.toNat_natCast]
    exact firstAt_by_key _ _ (key_le_iff B t) x xs
  · rw [hi, Int.toNat_natCast]
    exact (d.keep path).coeff _ _ hz

/-- A path priced from bounds on the original numerators and the common denominator. -/
theorem path_rational (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (place : Structured.At P e (code e))
    (h : Header mem l m n base (x :: xs).length) (d : Cleared B t mem l base (x :: xs))
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g) (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    let w := width e l m n base N (g + (denominator B t).size) v
    ∃ r k z, k ≤ steps m n N ∧ Path P (base + N) (Row.rate w) e mem (returnPC e) r k ∧
      Returned B t x xs l base r z :=
  path_rational_resident (g := g + (denominator B t).size) B t place h d
    (fun i j => (clear_size ..).trans (Nat.add_le_add_right (matrix i j) _))
    (fun i => (clear_size ..).trans (Nat.add_le_add_right (target i) _)) coeff

/-- The calling program resumes with the same state that witnesses the selection,
the preserved descriptor and input frame, the charged time and the peak bound. -/
theorem embedded_rational (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) {s : State}
    (place : Structured.At P s.pc (code s.pc)) (live : s.halted = false) (well : WellFormed s)
    (h : Header s.mem l m n base (x :: xs).length) (d : Cleared B t s.mem l base (x :: xs))
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g) (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    let w := width s.pc l m n base N (g + (denominator B t).size) v
    ∃ r k z, k ≤ steps m n N ∧ run P k s = PMF.pure r ∧
      r.pc = returnPC s.pc ∧ r.halted = false ∧ Returned B t x xs l base r.mem z ∧
      (∀ a, base + N ≤ a → r.mem a = s.mem a) ∧
      r.time ≤ s.time + steps m n N * Row.rate w ∧ r.peak ≤ s.peak + 2 * (r.time - s.time) := by
  obtain ⟨u, k, z, hk, path, out⟩ := path_rational B t place h d matrix target coeff
  obtain ⟨r, law, pc, memory, halted, clock⟩ := path.run_eq s rfl rfl live
  refine ⟨r, k, z, hk, law, pc, halted, memory.symm ▸ out, ?_,
    clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _),
    peak_le_initial_plus_twice_elapsed P k s r well (by rw [law]; simp)⟩
  intro a ha
  rw [memory]
  exact path.frame ha

/-- A halting run priced from the widths of the actual cleared integers.
The caller supplies the same resident arrays and coefficient bound as in `rational`. -/
theorem rational_resident (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (h : Header mem l m n base (x :: xs).length) (d : Cleared B t mem l base (x :: xs))
    (matrix : ∀ i j, bits (clear (denominator B t) (B i j)) ≤ g)
    (target : ∀ i, bits (clear (denominator B t) (t i)) ≤ g)
    (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    let w := width 0 l m n base N g v
    ∃ r i z, run host (steps m n N + 1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      r.mem 3 = ↑(i : ℕ) ∧ r.mem 2 = key B t z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (squared B t) (x :: xs) i ∧
      (∀ j : Fin n, r.mem (l.coeff + i * n + j.val) = z j) ∧
      Program.ScoresAt r.mem base ((x :: xs).map (key B t)) ∧
      (∀ a, base + N ≤ a → r.mem a = mem a) ∧
      r.time ≤ steps m n N * Row.rate w + 1 ∧ r.peak ≤ space mem + 2 * r.time := by
  intro N w
  have place : Structured.At host 0 (code 0) := (Structured.At.self host).left
  obtain ⟨q, k, z, hk, path, out⟩ := path_rational_resident B t place h d matrix target coeff
  obtain ⟨r, law, done, state, cost, peak⟩ :=
    path.halt (by rfl) (fuel := steps m n N + 1) (Nat.add_le_add_right hk 1)
  refine ⟨r, (q 3).toNat, z, law, done, ?_, state.symm ▸ out.score, out.found, out.first,
    ?_, state.symm ▸ out.scores, ?_, ?_, peak⟩
  · rw [state, out.index, Int.toNat_natCast]
  · rw [state]
    exact out.coeff
  · intro a ha
    rw [state]; exact path.frame ha
  · exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1)

/-- Correctness and bit costs of computing and selecting the first minimum.
The coefficient cells at the returned index remain equal to the original
record. The caller may subsequently copy them to a public output buffer. -/
theorem rational (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (h : Header mem l m n base (x :: xs).length) (d : Cleared B t mem l base (x :: xs))
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g) (coeff : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (x :: xs).length
    let w := width 0 l m n base N (g + (denominator B t).size) v
    ∃ r i z, run host (steps m n N + 1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      r.mem 3 = ↑(i : ℕ) ∧ r.mem 2 = key B t z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (squared B t) (x :: xs) i ∧
      (∀ j : Fin n, r.mem (l.coeff + i * n + j.val) = z j) ∧
      Program.ScoresAt r.mem base ((x :: xs).map (key B t)) ∧
      (∀ a, base + N ≤ a → r.mem a = mem a) ∧
      r.time ≤ steps m n N * Row.rate w + 1 ∧ r.peak ≤ space mem + 2 * r.time :=
  rational_resident (g := g + (denominator B t).size) B t h d
    (fun i j => (clear_size ..).trans (Nat.add_le_add_right (matrix i j) _))
    (fun i => (clear_size ..).trans (Nat.add_le_add_right (target i) _)) coeff

end CVPBase.Selection.Batch
