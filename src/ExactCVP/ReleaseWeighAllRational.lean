import ExactCVP.ReleaseWeighAllCost

/-!
# Specialization to Lean rational scores

The general contracts refer to the quotient of each resident pair. For callers
with the numerator and denominator of a Lean rational these formulas simplify
to the original function v and scale Q.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

variable {W : Window} {N a d c b w t : ℕ} {m : Memory} {v : Fin N → ℚ} {Q : ℚ}

/-- Encode the canonical numerator and denominator of every score. -/
def canonical (v : Fin N → ℚ) : Fin N → Fraction := fun i => Fraction.ofRat (v i)

@[simp] theorem values_canonical (v : Fin N → ℚ) : values (canonical v) = v := by
  funext i
  exact Fraction.value_ofRat _

/-- This input predicate unfolds to field equalities in the original memory. -/
abbrev RationalInputs (m : Memory) (a d b : ℕ) (v : Fin N → ℚ) (Q : ℚ) :=
  Inputs m a d b (canonical v) (Fraction.ofRat Q)

structure RationalResult (a d b : ℕ) (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (m : Memory) : Prop where
  inputs : RationalInputs m a d b v Q
  minNum : m 215 = (minimum v hN).num
  minDen : m 216 = ((minimum v hN).den : ℤ)
  cell : ∀ i : Fin N, m (d+i.val) = (lookup (build v hN Q b) i : ℤ)

theorem Result.canonical_result {hN : 0 < N}
    (out : Result a d b (canonical v) hN (Fraction.ofRat Q) m) :
    RationalResult a d b v hN Q m := by
  obtain ⟨i, best, eq⟩ := out.best
  rw [values_canonical] at eq
  have same : v i = minimum v hN := (Fraction.value_ofRat _).symm.trans eq
  refine ⟨out.inputs, ?_, ?_, ?_⟩
  · rw [← same]
    exact best.num
  · rw [← same]
    exact best.den
  · simpa only [values_canonical, Fraction.value_ofRat] using out.cell

theorem rational_runs (layout : Layout W a d N) (wide : width w t b ≤ (W.env 0).width)
    (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (hb : 0 < b) (input : RationalInputs m a d b v Q) :
    Runs W text m (ticks N b) (writes d N) (RationalResult a d b v hN Q) := by
  have cert := runs layout wide hN (v := canonical v) (Q := Fraction.ofRat Q)
    (by simpa using hQ) (fun i => hv i) ht hb input
  exact cert.result (fun _ _ out => out.canonical_result)

theorem rational_full_runs (layout : FullLayout W a d c N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (hb : 0 < b) (input : RationalInputs m a d b v Q)
    (addr : m 223 = (c : ℤ)) :
    Runs W fullText m (fullTicks N b) (fullWrites d c N)
      (fun u => RationalResult a d b v hN Q u ∧
        u 25 = (Suffix.total (build v hN Q b) : ℤ) ∧
        ∀ i : Fin N, u (c+i.val) = (((weights (build v hN Q b)).take (i.val+1)).sum : ℤ)) := by
  have cert := full_runs layout wide hN (v := canonical v) (Q := Fraction.ofRat Q)
    (by simpa using hQ) (fun i => hv i) ht hb input addr
  apply cert.result
  intro u _ out
  exact ⟨out.table.canonical_result, by simpa only [values_canonical, Fraction.value_ofRat]
    using out.total, by simpa only [values_canonical, Fraction.value_ofRat] using out.cell⟩

#print axioms canonical
#print axioms rational_runs
#print axioms rational_full_runs

end CVPRelease.WeighAll
