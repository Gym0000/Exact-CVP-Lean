/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchLoop
public import CVPBase.Selection.Finish
public import CVPBase.Selection.Spec

/-!
# Generating and selecting scores in one execution

The input consists of already placed integer arrays and shape registers.
The caller reserves space for one score per candidate. No initial values
are required anywhere in this output table. The code returns the winning
score and the first minimizing index. The original records remain in memory.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.RAM CVPBase.Distance

/-- The scanner runs on the memory and clock left by the producer. -/
def code (e : ℕ) : Program := producer e ++ Finish.code (e + 45)

/-- No instruction duplication depends on dimensions or the number of candidates. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 64 := rfl

/-- A linear step budget in the number of candidates. This includes the
outer loop, reloading the table parameters, scanning, and index recovery. -/
def steps (m n count : ℕ) := count * (perCandidate m n + 9) + 8

variable {P : Program} {e m n base g v : ℕ} {l : Rows.Layout} {mem : Memory}
  {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ} {x : Fin n → ℤ} {xs : List (Fin n → ℤ)}

/-- The producer and scanner share a single rate. The end pointer includes
the whole output table and the charge depends on its bit width.
The original table base and count remain in registers 26 and 27. -/
theorem path_run_with_registers (place : Structured.At P e (code e))
    (h : Header mem l m n base (x :: xs).length)
    (data : Data mem l (base + (x :: xs).length) A u (x :: xs))
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v)
    (hu : ∀ i, bits (u i) ≤ g) :
    let w := width e l m n base (x :: xs).length g v
    let win := firstMin (intSquared A u x) (xs.map (intSquared A u))
    ∃ r k, k ≤ steps m n (x :: xs).length ∧
      Path P (base + (x :: xs).length) (Row.rate w) e mem (e + 64) r k ∧
      Program.ScoresAt r base ((x :: xs).map (intSquared A u)) ∧ r 2 = win.2 ∧ r 3 = ↑win.1 ∧
      r 26 = ↑base ∧ r 27 = ↑(x :: xs).length := by
  intro w win
  unfold code at place
  obtain ⟨q, made, addr, count, table⟩ := produce place.left h data ha hz hu
  have endWidth : (base + (x :: xs).length).size ≤ w := Nat.le_add_left ..
  have hi : (base + (xs.map (intSquared A u)).length).size ≤ w := by
    rw [List.length_map]
    exact (Nat.size_le_size (Nat.add_le_add_left (Nat.le_succ xs.length) base)).trans endWidth
  have endCode : (e + 45 + 19).size ≤ w := by
    change (e + 64).size ≤ w
    unfold w width; omega
  have right : Structured.At P (e + 45) (Finish.code (e + 45)) := place.right
  have allScores : ∀ y ∈ (x :: xs).map (intSquared A u), bits y ≤ w := by
    intro y hy
    obtain ⟨z, member, rfl⟩ := List.mem_map.mp hy
    apply (intSquared_size A u z ha hu (hz z member)).trans
    unfold w width Rows.width
    omega
  have cn : q 27 = ↑((xs.map (intSquared A u)).length + 1) := by
    rw [List.length_map]; exact count
  obtain ⟨r, k, hk, scan, val, idx⟩ :=
    Finish.path_run (x := intSquared A u x) right addr cn h.low table endCode hi allScores
  have rate : Program.rate w ≤ Row.rate w := Nat.le_add_right ..
  have lo := h.low
  have hiBase : 8 ≤ base := by omega
  have full := made.seq ((scan.mono_rate rate).widen (hiBase.trans (Nat.le_add_right ..)))
  refine ⟨r, _, ?_, full, table.keep_of_path hiBase scan, val, idx,
    (scan.frame (by decide : 8 ≤ 26)).trans addr, (scan.frame (by decide : 8 ≤ 27)).trans count⟩
  rw [List.length_map] at hk
  unfold steps
  rw [Nat.mul_add]
  simp only [List.length_cons]
  omega

/-- The original path interface, for callers that do not need the descriptor registers.
Use `path_run_with_registers` to retain the table base and count as well. -/
theorem path_run (place : Structured.At P e (code e))
    (h : Header mem l m n base (x :: xs).length)
    (data : Data mem l (base + (x :: xs).length) A u (x :: xs))
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v)
    (hu : ∀ i, bits (u i) ≤ g) :
    let w := width e l m n base (x :: xs).length g v
    let win := firstMin (intSquared A u x) (xs.map (intSquared A u))
    ∃ r k, k ≤ steps m n (x :: xs).length ∧
      Path P (base + (x :: xs).length) (Row.rate w) e mem (e + 64) r k ∧
      Program.ScoresAt r base ((x :: xs).map (intSquared A u)) ∧ r 2 = win.2 ∧ r 3 = ↑win.1 := by
  obtain ⟨r, k, hk, path, tab, value, idx, _, _⟩ :=
    path_run_with_registers place h data ha hz hu
  exact ⟨r, k, hk, path, tab, value, idx⟩

/-- Selection from placed integer operands. Cell 3 is the exact signed
representation of a valid index, and cell 2 is the score of that occurrence. -/
theorem embedded {s : State} (place : Structured.At P s.pc (code s.pc))
    (live : s.halted = false) (well : WellFormed s)
    (h : Header s.mem l m n base (x :: xs).length)
    (data : Data s.mem l (base + (x :: xs).length) A u (x :: xs))
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ z ∈ x :: xs, ∀ j, bits (z j) ≤ v)
    (hu : ∀ i, bits (u i) ≤ g) :
    let count := (x :: xs).length
    let w := width s.pc l m n base count g v
    ∃ t k i z, k ≤ steps m n count ∧ run P k s = PMF.pure t ∧
      t.pc = s.pc + 64 ∧ t.halted = false ∧
      t.mem 3 = ↑(i : ℕ) ∧ t.mem 2 = intSquared A u z ∧ (x :: xs)[i]? = some z ∧
      FirstAt (intSquared A u) (x :: xs) i ∧
      Program.ScoresAt t.mem base ((x :: xs).map (intSquared A u)) ∧
      (∀ a, base + count ≤ a → t.mem a = s.mem a) ∧
      t.time ≤ s.time + steps m n count * Row.rate w ∧
      t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  obtain ⟨r, k, hk, path, table, val, idx⟩ := path_run place h data ha hz hu
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq s rfl rfl live
  have found := (firstMin_spec (intSquared A u x) (xs.map (intSquared A u))).1
  rw [← List.map_cons, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨z, hz', eq⟩ := found
  refine ⟨t, k, _, z, hk, law, pc, halt, by rw [mem, idx], by rw [mem, val, eq], hz',
    firstAt_by_key _ _ (fun _ _ => Iff.rfl) x xs, mem.symm ▸ table, ?_, ?_, ?_⟩
  · intro a above
    rw [mem]; exact path.frame above
  · exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  · exact peak_le_initial_plus_twice_elapsed P _ s t well (by rw [law]; simp)

end CVPBase.Selection.Batch
