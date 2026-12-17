/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchCall
public import CVPBase.Selection.BatchAdvance

/-!
# Generating all candidate scores

At each branch the table is partitioned into an immutable prefix of computed
scores and a suffix of unconstrained cells. All source arrays are above
the end of the table, so each write preserves all unread coefficients.
-/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.RAM CVPBase.Distance
open CVPBase.Selection.Program (ScoresAt)

variable {P : Program} {e m n base count g v w : ℕ} {l : Rows.Layout}
  {mem : Memory} {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
  {zs : List (Fin n → ℤ)} {xs : List ℤ}

/-- Each candidate pays for a test, six copies, a complete matrix call,
one indirect store, and the four instructions advancing the outer loop. -/
def perCandidate (m n : ℕ) := Rows.steps m n + 12

/-- Finish a partially written table. The length guard ensures that both
the last store and all intermediate stores fit the writable region. -/
theorem loop_path (place : Structured.At P e (producer e))
    (h : Ready mem l m n base count (base + xs.length) zs.length)
    (data : Data mem l (base + count) A u zs)
    (f : Bounds e l m n (base + count) zs.length g v w)
    (room : xs.length + zs.length = count) (prior : ScoresAt mem base xs)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ z ∈ zs, ∀ j, bits (z j) ≤ v)
    (hu : ∀ i, bits (u i) ≤ g) :
    ∃ r, Path P (base + count) (Row.rate w) (e + 4) mem (e + 45) r
        (zs.length * perCandidate m n + 2) ∧
      r 26 = ↑base ∧ r 27 = ↑count ∧ ScoresAt r base (xs ++ zs.map (intSquared A u)) := by
  induction zs generalizing mem l xs with
  | nil =>
    have test : Path P 30 (Row.rate w) (e + 4) mem (e + 5) mem 1 :=
      branch place h f.code (by simp)
    have donePath := jump place 5 45 rfl (by decide) h.one f.code
    have lo := h.low
    refine ⟨mem, ?_, h.table, h.length, ?_⟩
    · simpa using (test.seq donePath).widen (by omega : 30 ≤ base + count)
    · simpa using prior
  | cons z zs ih =>
    have lo := h.low
    simp only [List.length_cons] at h f room
    have hw := (Nat.size_le_size (by omega : zs.length + 1 ≤ base + count)).trans f.table
    have test : Path P 30 (Row.rate w) (e + 4) mem (e + 6) mem 1 :=
      branch place h f.code hw
    obtain ⟨r, call, ready, table⟩ :=
      score place h data f room prior ha (hz z List.mem_cons_self) hu
    obtain ⟨out, step, next⟩ := advance place ready f (by omega)
    have high : 30 ≤ base + count := by omega
    have iter := ((test.widen high).seq call).seq (step.widen high)
    have more := table.keep_of_path lo step
    let x := intSquared A u z
    have len : base + (xs ++ [x]).length = base + xs.length + 1 := by simp [Nat.add_assoc]
    rw [← len] at next
    obtain ⟨endMem, rest, ptr, size, filled⟩ :=
      ih next (data.keep iter).tail f.tail
        (by simp only [List.length_append, List.length_singleton]; omega)
        more (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    refine ⟨endMem, ?_, ptr, size, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      have lenStep : zs.length * perCandidate m n + perCandidate m n + 2 =
          1 + (6 + (Rows.steps m n + 1)) + 4 + (zs.length * perCandidate m n + 2) := by
        unfold perCandidate; omega
      rw [lenStep]
      exact iter.seq rest
    · simpa only [List.append_assoc, List.singleton_append, List.map_cons] using filled

/-- Produce all scores from an arbitrary initial destination table. The count
and table pointer remain available for a subsequent linear scan. -/
theorem produce (place : Structured.At P e (producer e)) (h : Header mem l m n base zs.length)
    (data : Data mem l (base + zs.length) A u zs)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ z ∈ zs, ∀ j, bits (z j) ≤ v)
    (hu : ∀ i, bits (u i) ≤ g) :
    let w := width e l m n base zs.length g v
    ∃ r, Path P (base + zs.length) (Row.rate w) e mem (e + 45) r
        (zs.length * perCandidate m n + 6) ∧
      r 26 = ↑base ∧ r 27 = ↑zs.length ∧ ScoresAt r base (zs.map (intSquared A u)) := by
  intro w
  have f : Bounds e l m n (base + zs.length) zs.length g v w :=
    bounds e l m n base zs.length g v
  have high := h.low.trans (Nat.le_add_right base zs.length)
  obtain ⟨r, initPath, ready⟩ := start place h f.table
  obtain ⟨out, rest, ptr, len, scores⟩ :=
    loop_path (xs := []) place ready (data.keep (initPath.widen high)) f (Nat.zero_add _)
      (ScoresAt.nil r base) ha hz hu
  refine ⟨out, ?_, ptr, len, scores⟩
  rw [show zs.length * perCandidate m n + 6 =
      4 + (zs.length * perCandidate m n + 2) by omega]
  exact (initPath.widen high).seq rest

end CVPBase.Selection.Batch
