/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchSetup

/-!
# Calling the shared scorer for the next record

Cells 18–23 retain the arguments that the row loop mutates in 8–13.
Each invocation reloads those arguments and pays for all six copies.
-/

@[expose] public section

namespace CVPBase.Selection.Batch
open CVPMachine.Algorithm CVPBase.Distance CVPBase.RAM
open CVPBase.Selection.Program (ScoresAt)

variable {P : Program} {e m n base count g v w limit left pos : ℕ} {l : Rows.Layout}
  {mem : Memory} {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
  {z : Fin n → ℤ} {zs : List (Fin n → ℤ)} {xs : List ℤ}

/-- A subroutine call starts from a fresh copy of the six input registers. -/
theorem prepare (place : Structured.At P e (producer e))
    (h : Ready mem l m n base count pos left) (f : Bounds e l m n limit left g v w) :
    ∃ r, Path P 17 (Row.rate w) (e + 6) mem (e + 12) r 6 ∧ Rows.Header r l m n := by
  let p := mem.update 8 m
  let q := p.update 9 n
  let r := q.update 10 l.matrix
  let s := r.update 11 l.target
  let t := s.update 12 l.coeff
  let out := t.update 13 l.stride
  have sizes := f.current
  unfold Rows.width Row.width at sizes
  have ms := Nat.size_le_size (Nat.le_add_left l.target m)
  have ns : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
  have asz := Nat.size_le_size (show l.matrix ≤ l.matrix + m * l.stride + n by omega)
  have tsz := Nat.size_le_size (Nat.le_add_right l.target m)
  have bsz := Nat.size_le_size (Nat.le_add_right l.coeff n)
  have a : Path P 17 (Row.rate w) (e + 6) mem (e + 7) p 1 :=
    copy (fetch place 6 (.add 8 18 29) rfl) (by decide) (by decide) (by decide)
      h.rows h.zero (by omega)
  have b : Path P 17 (Row.rate w) (e + 7) p (e + 8) q 1 :=
    copy (fetch place 7 (.add 9 19 29) rfl) (by decide) (by decide) (by decide)
      ((a.frame (by decide : 17 ≤ 19)).trans h.cols)
      ((a.frame (by decide : 17 ≤ 29)).trans h.zero) (by omega)
  have ab := a.seq b
  have c : Path P 17 (Row.rate w) (e + 8) q (e + 9) r 1 :=
    copy (fetch place 8 (.add 10 20 29) rfl) (by decide) (by decide) (by decide)
      ((ab.frame (by decide : 17 ≤ 20)).trans h.matrix)
      ((ab.frame (by decide : 17 ≤ 29)).trans h.zero) (by omega)
  have abc := ab.seq c
  have d : Path P 17 (Row.rate w) (e + 9) r (e + 10) s 1 :=
    copy (fetch place 9 (.add 11 21 29) rfl) (by decide) (by decide) (by decide)
      ((abc.frame (by decide : 17 ≤ 21)).trans h.target)
      ((abc.frame (by decide : 17 ≤ 29)).trans h.zero) (by omega)
  have abcd := abc.seq d
  have j : Path P 17 (Row.rate w) (e + 10) s (e + 11) t 1 :=
    copy (fetch place 10 (.add 12 22 29) rfl) (by decide) (by decide) (by decide)
      ((abcd.frame (by decide : 17 ≤ 22)).trans h.coeff)
      ((abcd.frame (by decide : 17 ≤ 29)).trans h.zero) (by omega)
  have prior := abcd.seq j
  have k : Path P 17 (Row.rate w) (e + 11) t (e + 12) out 1 :=
    copy (fetch place 11 (.add 13 23 29) rfl) (by decide) (by decide) (by decide)
      ((prior.frame (by decide : 17 ≤ 23)).trans h.stride)
      ((prior.frame (by decide : 17 ≤ 29)).trans h.zero) (by omega)
  refine ⟨out, prior.seq k, ?_⟩
  constructor <;> simp [out, t, s, r, q, p, Finsupp.update_apply]

/-- The final store and the row calls have a common rate which includes
the score cursor's actual address width. -/
theorem Bounds.rate_le (f : Bounds e l m n limit left g v w) (inside : pos < limit) :
    AppendScore.rate (e + 12) l m n g v pos ≤ Row.rate w := by
  refine max_le (Rows.row_rate_mono f.current) ?_
  have cursor := (Nat.size_le_size inside.le).trans f.table
  have cost := f.current
  unfold Rows.width at cost
  unfold Row.rate
  omega

/-- Compute the next score, store it at the prefix boundary, and recover
the caller's loop controls from the same final state. -/
theorem score (place : Structured.At P e (producer e))
    (h : Ready mem l m n base count (base + xs.length) (zs.length + 1))
    (data : Data mem l (base + count) A u (z :: zs))
    (f : Bounds e l m n (base + count) (zs.length + 1) g v w)
    (room : xs.length + (zs.length + 1) = count) (prior : ScoresAt mem base xs)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : ∀ i, bits (u i) ≤ g) :
    ∃ r, Path P (base + count) (Row.rate w) (e + 6) mem (e + 41) r
        (6 + (Rows.steps m n + 1)) ∧
      Ready r l m n base count (base + xs.length) (zs.length + 1) ∧
      ScoresAt r base (xs ++ [intSquared A u z]) := by
  have lo := h.low
  have inside : base + xs.length < base + count := by omega
  obtain ⟨r, setup, header⟩ := prepare place h f
  have dst : AppendScore.Destination r base xs l m n :=
    ⟨by omega, prior.keep_of_path (by omega) setup, (setup.frame le_rfl).trans h.cursor,
      data.safe inside⟩
  have head := (data.head (by omega)).keep setup
  have inner : Structured.At P (e + 12) (AppendScore.code (e + 12)) := by
    unfold producer at place
    exact place.left.right
  obtain ⟨out, call, result⟩ := AppendScore.path_run inner header head dst ha hz hu
  have path := (setup.widen (show 17 ≤ base + count by omega)).seq
    ((call.mono_rate (f.rate_le inside)).widen (show base + xs.length + 1 ≤ base + count by omega))
  refine ⟨out, path, h.keep ?_, result.table⟩
  intro i hi hlt
  exact (result.frame i hi (by omega)).trans (setup.frame hi)

end CVPBase.Selection.Batch
