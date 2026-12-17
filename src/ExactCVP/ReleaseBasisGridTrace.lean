import ExactCVP.ReleaseBasisGridCost

/-! # A single exact trace for all embeddings

Only the query normalization and resident scan have data-dependent clocks.
The witnesses below keep both counts, and the actual memory reached at each
interface, before any host program is chosen.
-/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

variable {r p b d z : Memory} {j k : ℕ} {log : Edge.Log}

def duration (m n j l : ℕ) :=
  rowTicks m n + (BatchSetup.prepareTicks n + j) + (1 + (l + 4))

structure Trace (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (A : Basis m n) (w : ℕ) (s r p u b d z : Memory) (j : ℕ)
    (log : Edge.Log) : Prop where
  transpose : ExactRun (window a m n w) rowText s r (rowTicks m n) (rowWrites a m n)
  signed : RowResult c L a X y D A s r
  prepare : ExactRun (window a m n w) BatchSetup.prepare r p (BatchSetup.prepareTicks n)
    (BatchSetup.prepareWrites (afterRows a m n) m n n)
  operands : QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n) D (rows X) 1 p
  normalize : ExactRun (window a m n w) QueryRAM.queryText p u j
    (QueryRAM.writes (fieldBase a m n) m n)
  queryBound : j ≤ QueryRAM.ticks m n w
  fields : Fields c L a X y D A w s u
  generate : GridPath a A w u b d z log

theorem trace (h : Start c L a X y D A t w s) :
    ∃ r p u b d z j log, Trace c L a X y D A w s r p u b d z j log := by
  obtain ⟨r, transpose, signed⟩ := row_exact h
  obtain ⟨p, prep, inp, _, _⟩ := BatchSetup.prepare_exact signed.entry (prepare_room a m n w)
  have fit : Edge.FitsTable w (rows X) := fun i j => h.small.1 j i
  obtain ⟨u, j, steps, bound, _, fr, pre⟩ := QueryRAM.identity_run (query_layout h.layout w)
    inp.input signed.entry.rep h.rep.pos h.denBits fit (query_width m n w)
  have query : ExactRun (window a m n w) QueryRAM.queryText p u j
      (QueryRAM.writes (fieldBase a m n) m n) := ⟨steps, fr, pre⟩
  obtain ⟨v, _, call, _, fields, _, _⟩ := normalize_runs h signed
  have eq := (Pivot.steps_unique call (join prep query).steps).2
  subst v
  obtain ⟨b, d, z, log, path⟩ := grid_path h.layout h.bound fields
  exact ⟨r, p, u, b, d, z, j, log, transpose, signed, prep, inp.input, query, bound,
    fields, path⟩

namespace Trace
variable (h : Trace c L a X y D A w s r p u b d z j log)
include h

theorem path :
    ExactRun (window a m n w) text s z (duration m n j log.length)
      (writes a m n (Grid.entryBits A)) :=
  join (join h.transpose (join h.prepare h.normalize)) h.generate.path

theorem measured :
    duration m n j log.length ≤ fieldTicks m n w + gridTicks m n (Grid.entryBits A) :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left h.queryBound _) _)
    (Nat.add_le_add_left (Nat.add_le_add_right h.generate.duration _) _)

theorem bound (hg : Grid.entryBits A ≤ w) : duration m n j log.length ≤ ticks m n w := by
  apply h.measured.trans
  have := GridRAM.ticks_mono (m := m) (n := n) hg
  unfold ticks gridTicks
  omega

theorem result (lay : Layout L m n a) : Result c L a X y D A w s z :=
  h.generate.result lay h.fields

end Trace

/-- The same trace gives a structured contract at its precise duration
and an instruction-by-instruction prefix restriction. -/
theorem certified (h : Start c L a X y D A t w s) :
    ∃ z k, k ≤ ticks m n w ∧
      ExactRun (window a m n w) text s z k (writes a m n (Grid.entryBits A)) ∧
      Runs (window a m n w) text s k (writes a m n (Grid.entryBits A))
        (fun u => u = z ∧ Result c L a X y D A w s u) ∧
      PrefixIn text s k (writes a m n (Grid.entryBits A)) ∧
      SameOutside (writes a m n (Grid.entryBits A) \ indexRegs) s z ∧
      readGrid z = GridSolve.widths A := by
  obtain ⟨_, _, _, _, _, z, j, log, tr⟩ := trace h
  have res := tr.result h.layout
  exact ⟨z, duration m n j log.length, tr.bound h.bound, tr.path, tr.path.runs ⟨rfl, res⟩,
    tr.path.writes, final_frame tr.path.frame res, res.decode⟩

#print axioms trace
#print axioms Trace.path
#print axioms Trace.measured
#print axioms Trace.bound
#print axioms Trace.result
#print axioms certified

end CVPRelease.BasisGrid
