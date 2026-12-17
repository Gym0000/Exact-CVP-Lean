import ExactCVP.ReleaseColumnRAMLink

/-! # Flat readback of both blocks and a signed rectangular execution -/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (execute loadBits init)
open SafeStart (free)

variable {m n p q : ℕ} {v u : Memory} {X : Split.IntTable m n} {t : Fin m → ℤ}

/-- The consecutive words of a table and a trailing vector. The length
of the trailing vector can differ from either dimension. -/
def packed {d : ℕ} (X : Split.IntTable m n) (y : Fin d → ℤ) : List ℤ :=
  List.ofFn (Fin.append (fun i : Fin (m*n) => X i.divNat i.modNat) y)

theorem packed_iff {d : ℕ} {y : Fin d → ℤ} :
    WordsAt v p (packed X y) ↔ Edge.TableAt v p X ∧ Edge.RowAt v (p+m*n) y := by
  rw [packed, ← Edge.rowAt_iff_words, Edge.tableAt_iff_flat]
  constructor
  · intro h
    constructor
    · intro i
      have cell := h (Fin.castAdd d i)
      rw [Fin.append_left] at cell
      exact cell
    · intro i
      have cell := h (Fin.natAdd (m*n) i)
      rw [Fin.append_right] at cell
      rw [Nat.add_assoc]
      exact cell
  · rintro ⟨a,b⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact a j
    · rw [Fin.append_right]
      have cell := b j
      rw [Nat.add_assoc] at cell
      exact cell

theorem Cached.words (h : Cached p q X t u) :
    WordsAt u p (packed X t) ∧ WordsAt u q (packed (fun j i => X i j) t) :=
  ⟨packed_iff.mpr ⟨h.original.matrix, h.original.target⟩, packed_iff.mpr ⟨h.columns, h.target⟩⟩

theorem Result.words {B : Basis m n} {target : Fin m → ℚ} {c : Schedule}
    (h : Result c B target v p q u) :
    WordsAt u p (packed (rowData B target) (GramScale.rhs B target)) ∧
    WordsAt u q (packed (GramScale.columns B target) (GramScale.rhs B target)) :=
  ⟨packed_iff.mpr ⟨h.prepared.matrix target 0, h.prepared.left⟩,
    packed_iff.mpr ⟨h.columns, h.rhs⟩⟩

namespace Boundary

def rectangle : Basis 3 2 := Matrix.of ![![-3/4,0], ![1/6,1/2], ![-2,5]]
def target : Fin 3 → ℚ := ![-1/3,2/5,0]

theorem numeric :
    Twice.inputDen rectangle target = 720 ∧
    packed (rowData rectangle target) (GramScale.rhs rectangle target) =
      [-540,0,120,360,-1440,3600,-240,288,0] ∧
    packed (GramScale.columns rectangle target) (GramScale.rhs rectangle target) =
      [-540,120,-1440,0,360,3600,-240,288,0] := by decide +kernel

/-- A real positive-rank run. The denominator product exceeds the
least common multiple. The target is appended in the same order twice. -/
theorem rectangular (rest : Program) :
    let c : Schedule := ⟨0,100000⟩
    let P := fixed c ++ rest
    let xs := cvpBits rectangle target
    ∃ x z, execute P xs (SafeStart.fixedTicks c 3 2 xs.length) = PMF.pure x ∧
      run P 325 x = PMF.pure z ∧ z.pc = 261 ∧ z.halted = false ∧ z.mem 220 = 720 ∧
      WordsAt z.mem (x.mem 206).toNat [-540,0,120,360,-1440,3600,-240,288,0] ∧
      WordsAt z.mem ((x.mem 206).toNat+9) [-540,120,-1440,0,360,3600,-240,288,0] ∧
      z.mem 217 = x.mem 206+18 ∧ Guest.Clean (z.mem 217).toNat z.mem ∧
      ∀ fuel, run P (325+fuel) x = run P fuel z := by
  intro c P xs
  obtain ⟨x, z, h, law, _, _, pc, live, _⟩ :=
    fixed_run (c := c) rest rectangle target (fun _ => le_rfl)
  have out := h.phase.result
  have data := out.words
  rw [numeric.2.1, numeric.2.2] at data
  have den := out.prepared.common
  rw [numeric.1] at den
  have next := out.pointers.next
  rw [h.loaded.ready.firstFree, Int.toNat_natCast] at next
  refine ⟨x, z, law, h.phase.law, pc, live, den, data.1, data.2, ?_,
    out.physical.2.2.2.1, h.phase.resume⟩
  rw [next, h.loaded.ready.firstFree, Nat.cast_add, Nat.cast_add]
  omega

#print axioms numeric
#print axioms rectangular
end Boundary
end CVPRelease.ColumnRAM
