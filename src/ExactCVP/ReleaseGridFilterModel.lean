import ExactCVP.ReleaseWindowStep
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseGramRebase

/-! # Ordered unreduced widths and the zero-offset cut -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

def fraction (q : Width) : PickScan.Fraction := ⟨q.1, q.2⟩

def Positive (qs : List Width) : Prop := ∀ q ∈ qs, 0 < q.1 ∧ 0 < q.2

theorem grid_positive (A : Basis m n) : Positive (GridRAM.output A) := by
  intro q h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, y, _⟩ := Grid.matrixGrid_valid A hw
  exact ⟨Nat.mul_pos x x, Nat.mul_pos y y⟩

theorem positive_decode (h : 0 < q.1 ∧ 0 < q.2) : 0 < GridSolve.decode q := by
  rw [GridSolve.decode_eq]
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

theorem fraction_val (q : Width) :
    ((fraction q).num : ℚ) / (fraction q).den = GridSolve.decode q := by
  simp [fraction, GridSolve.decode_eq]

def lower (A : Basis m n) (q : Width) := (Projector.step A (GridSolve.decode q) n).cut.val

theorem lower_le (A : Basis m n) (q : Width) : lower A q ≤ n :=
  Nat.le_of_lt_succ (Fin.isLt _)

/-- The unscaled, original-basis lower cut is the physical result at port 51. -/
theorem measured (out : WindowStep.Chosen a 0 C (fraction q)
    (Pick.suffixData (gsLengthSq A) 0) (GridSolve.decode q) u) :
    u 51 = (lower A q : ℤ) := by
  have same : Projector.squares A = gsLengthSq A := funext (Projector.squares_eq A)
  rw [lower, ← Projector.image_zero A, Projector.step_image, same]
  exact out.answer.saved.lo

def keep (A : Basis m n) (d : ℕ) (q : Width) : Bool :=
  GridSolve.allowed A d (GridSolve.decode q)

theorem keep_iff : keep A d q = true ↔ 16*d ≤ lower A q := decide_eq_true_iff

def accepted (A : Basis m n) (d : ℕ) (qs : List Width) := qs.filter (keep A d)

theorem length_le (A : Basis m n) (d : ℕ) (qs : List Width) :
    (accepted A d qs).length ≤ qs.length := List.length_filter_le ..

/-- Filtering commutes with decoding, with all repetitions in their input order. -/
theorem ordered (A : Basis m n) (d : ℕ) (qs : List Width) :
    (accepted A d qs).map GridSolve.decode =
      (qs.map GridSolve.decode).filter (GridSolve.allowed A d) := by
  rw [accepted, List.filter_map]
  rfl

theorem read_pack (h : WordsAt u b (pack qs)) :
    (List.range qs.length).map (pairValue u b) = qs.map GridSolve.decode := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have eq := (GridRAM.pack_iff qs).mp h i (by simpa using hj)
    rw [List.getElem_map, List.getElem_range, List.getElem_map, GridSolve.decode_eq, pairValue,
      eq.1, eq.2]
    simp

theorem read_grid (h : WordsAt u b (pack (accepted A d (GridRAM.output A)))) :
    (List.range (accepted A d (GridRAM.output A)).length).map (pairValue u b) =
      GridSolve.positions A d := (read_pack h).trans (ordered ..)

#print axioms accepted
#print axioms measured
#print axioms ordered
#print axioms read_grid

end CVPRelease.GridFilter
