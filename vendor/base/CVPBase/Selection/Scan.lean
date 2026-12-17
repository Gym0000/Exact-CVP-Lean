/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Compare

/-! # Execution from a nonempty table, including placement in a larger program -/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm
open CVPBase.RAM
variable {P : Program} {e w : ℕ}

/-- One loop traversal consumes at most nine instructions per remaining
score. The final decrement and two control transfers cost three more. -/
theorem loop_path (h : Placed P e w) (m : Memory) (b i : ℕ)
    (p : ℕ × ℤ) (xs : List ℤ) (low : 8 ≤ b)
    (hm : Ready m b (b + i) xs.length p)
    (data : ScoresAt m (b + i + 1) xs) (width : (b + i + xs.length).size ≤ w)
    (hp : bits p.2 ≤ w) (scores : ∀ x ∈ xs, bits x ≤ w) :
    ∃ u k, k ≤ 9 * xs.length + 3 ∧ Path P 8 (rate w) (e + 4) m (e + 15) u k ∧
      Winner u b (scan p (i + 1) xs) := by
  induction xs generalizing m i p with
  | nil =>
    have hn : (0 + 1 : ℕ).size ≤ w := (Nat.size_le_size (by simp; omega :
      0 + 1 ≤ b + i + ([] : List ℤ).length)).trans width
    have test : Path P 8 (rate w) (e + 4) m (e + 6) (m.update 0 0) 2 :=
      test_count h m b (b + i) 0 p hm hn
    have donePath := jump_always h (m.update 0 0) 6 15 rfl (by decide)
      (by simp [Finsupp.update_apply, hm.one])
    refine ⟨_, 3, by simp, test.seq donePath, ⟨?_, ?_⟩⟩ <;>
      simp [scan, Finsupp.update_apply, hm.score, hm.pointer]
  | cons x xs ih =>
    simp only [List.length_cons] at width hm
    have hn : (xs.length + 2).size ≤ w :=
      (Nat.size_le_size (by omega : xs.length + 2 ≤ b + i + (xs.length + 1))).trans width
    have ha : (b + i + 1).size ≤ w :=
      (Nat.size_le_size (by omega : b + i + 1 ≤ b + i + (xs.length + 1))).trans width
    have hw := scores x List.mem_cons_self
    obtain ⟨v, first, hv, val⟩ := read_next h m b (b + i) xs.length p x hm
      (by omega) data.head hn ha hw
    rw [Nat.add_assoc b i 1] at hv ha
    obtain ⟨u, k, hk, second, hu⟩ := compare_step h v b (i + 1) xs.length p x hv val ha hp hw
    have preserve := data.tail.keep (by omega) (first.seq second)
    rw [Nat.add_assoc b i 1] at preserve
    have wide : (b + (i + 1) + xs.length).size ≤ w := by
      rw [show b + (i + 1) + xs.length = b + i + (xs.length + 1) by omega]
      exact width
    have newBest : bits (update p (i + 1) x).2 ≤ w := by
      unfold update
      split
      · exact hw
      · exact hp
    obtain ⟨r, j, hj, rest, win⟩ := ih u (i + 1) _ hu preserve wide newBest
      (fun y hy => scores y (List.mem_cons_of_mem _ hy))
    exact ⟨r, 4 + k + j, by simp only [List.length_cons]; omega,
      (first.seq second).seq rest, win⟩

/-- Input contract. The data consist of consecutive signed integer scores. -/
structure Input (m : Memory) (b : ℕ) (x : ℤ) (xs : List ℤ) : Prop where
  /-- All scores lie above the scratch registers. -/
  low : 8 ≤ b
  /-- The table contains the head and the remaining entries. -/
  count : m 0 = ↑(xs.length + 1)
  /-- The initial cursor points at the head. -/
  cursor : m 1 = ↑b
  /-- Consecutive cells contain the scores in the specified order. -/
  data : ScoresAt m b (x :: xs)

/-- Covers the score width, last table address, and largest absolute jump target. -/
def widthBound (entry base lastOffset scoreBits : ℕ) : ℕ :=
  max scoreBits (max (base + lastOffset).size (entry + 15).size)

/-- Initialization and the complete scan take at most nine steps per tail entry plus seven
fixed steps. -/
theorem scan_path (h : Placed P e w) {m : Memory} {b : ℕ} {x : ℤ} {xs : List ℤ}
    (input : Input m b x xs) (hw : (b + xs.length).size ≤ w)
    (scores : ∀ y ∈ x :: xs, bits y ≤ w) :
    ∃ u k, k ≤ 9 * xs.length + 7 ∧ Path P 8 (rate w) e m (e + 15) u k ∧
      Winner u b (firstMin x xs) := by
  have wx := scores x List.mem_cons_self
  obtain ⟨v, initPath, hv⟩ := begin_scan h m b xs.length x input.low
    input.count input.cursor input.data.head ((Nat.size_le_size (Nat.le_add_right ..)).trans hw) wx
  have tail := input.data.tail.keep (by have := input.low; omega) initPath
  obtain ⟨u, k, bound, path, win⟩ := loop_path h v b 0 (0, x) xs input.low hv tail hw wx
    (fun y hy => scores y (List.mem_cons_of_mem _ hy))
  exact ⟨u, 4 + k, by omega, initPath.seq path, win⟩

/-- The fragment really returns to the caller. The score table and all
other memory from address 8 onwards are unchanged. The clock starts at
the caller's actual accumulated charge. -/
theorem embedded {s : State} {b v : ℕ} {x : ℤ} {xs : List ℤ}
    (hc : Structured.At P s.pc (code s.pc)) (live : s.halted = false)
    (well : WellFormed s) (input : Input s.mem b x xs)
    (scores : ∀ y ∈ x :: xs, bits y ≤ v) :
    let w := widthBound s.pc b xs.length v
    ∃ k t, k ≤ 9 * xs.length + 7 ∧ run P k s = PMF.pure t ∧
      t.pc = s.pc + 15 ∧ t.halted = false ∧ Winner t.mem b (firstMin x xs) ∧
      (∀ a, 8 ≤ a → t.mem a = s.mem a) ∧
      t.time ≤ s.time + (9 * xs.length + 7) * rate w ∧
      t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  let w := widthBound s.pc b xs.length v
  have place : Placed P s.pc w := ⟨hc, le_max_of_le_right (le_max_right ..)⟩
  obtain ⟨u, k, hk, path, win⟩ := scan_path place input
    (le_max_of_le_right (le_max_left ..))
    (fun y h => le_max_of_le_left (scores y h))
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq s rfl rfl live
  have peak := peak_le_initial_plus_twice_elapsed P k s t well (by rw [law]; simp)
  exact ⟨k, t, hk, law, pc, halt, mem.symm ▸ win,
    fun a ha => by rw [mem]; exact path.frame ha,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _), peak⟩

end CVPBase.Selection.Program
