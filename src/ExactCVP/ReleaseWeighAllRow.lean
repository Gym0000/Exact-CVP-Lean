import ExactCVP.ReleaseIntegerTable
import ExactCVP.ReleasePrefix

/-!
# One table entry in a caller-supplied window

The register interface and code are exactly those of IntegerTable. The width
parameter bounds the machine operands, even inside the Machin and Taylor loops.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

/-- A quartic in the three external width budgets. -/
def width (w t b : ℕ) : ℕ := GaussRAM.width (coinWidth w t + b)

theorem width_eq (w t b : ℕ) :
    let d := 2*w+t+1+b
    width w t b = 4096 * (2*d+8)^2 + 10*(d+1) +
      (4096 * (2*d+8)^2 + 20*(d+1) + 2)^2 + 1 :=
  GaussRAM.width_eq _

theorem width_small (w t b : ℕ) :
    2*w+t+1+b ≤ width w t b := by
  apply le_trans _ (GaussRAM.argWidth_le _)
  apply le_trans _ (GaussRAM.small_le _)
  unfold coinWidth
  omega

variable {W : Window} {m : Memory} {N w t b : ℕ} {v : Fin N → ℚ} {Q : ℚ}

theorem width_products (wide : width w t b ≤ (W.env 0).width) :
    coinWidth w t ≤ (W.env 0).width :=
  (Nat.le_add_right _ b).trans ((width_small w t b).trans wide)

section Row
variable (room : ctl < W.hi) (wide : width w t b ≤ (W.env 0).width)
    (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w) (ht : ratBits Q ≤ t)
    (hb : 0 < b) (i : Fin N)

include room wide hQ hv ht hb

/-- Exact count, including the shorter branch at and beyond the cutoff. -/
theorem row_exact (a : RowInputs m b (v i) (minimum v hN) Q) :
    ExpLoop.Exact W rowText m (IntegerTable.rowSteps b (v i) (minimum v hN) Q)
      rowWrites (fun z => z 20 = (lookup (build v hN Q b) i : ℤ)) := by
  have first := IntegerTable.prepare_exact room (width_products wide)
    a (hv i) (IntegerTable.minimum_width hN hv) ht
  apply first.seq Finset.subset_union_left Finset.subset_union_right
  intro u _ input
  obtain ⟨hx, hy, bx, by', _⟩ := IntegerTable.row_words hN hQ hv ht b i
  obtain ⟨z, path, result, frame, pre⟩ :=
    GaussRAM.exact_of_width room wide input.gauss hx hy bx by'
  refine ⟨z, path, ?_, frame, pre⟩
  rw [IntegerTable.lookup_coin v hN Q b hb]
  exact result.answer

/-- The same fixed code with a uniform per-row bound. -/
theorem row_runs (a : RowInputs m b (v i) (minimum v hN) Q) :
    Runs W rowText m (201*b + 532) rowWrites
      (fun z => z 20 = (lookup (build v hN Q b) i : ℤ)) := by
  have first := IntegerTable.prepare_exact room (width_products wide)
    a (hv i) (IntegerTable.minimum_width hN hv) ht
  rw [show 201*b + 532 = 6 + GaussRAM.ticks b by unfold GaussRAM.ticks; omega]
  apply first.runs.seq
  intro u _ input
  obtain ⟨hx, hy, bx, by', _⟩ := IntegerTable.row_words hN hQ hv ht b i
  apply (GaussRAM.runs_of_width room wide input.gauss hx hy bx by').result
  intro z _ result
  rw [IntegerTable.lookup_coin v hN Q b hb]
  exact result.answer

end Row

#print axioms width
#print axioms row_exact
#print axioms row_runs

end CVPRelease.WeighAll
