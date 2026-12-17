import ExactCVP.ReleaseAdaptiveTrial

/-!
# One signed AVW minimum search on the host

All plans use the same padded side, amplification precision, placed solver
and caller. The output is an option, so the law includes verification
failure as well as every coordinate, canonical or otherwise.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm CVPRelease.Flow
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open scoped ENNReal

variable {N : ℕ} {Z : Program} {T : ℕ → ℕ} {s : State} {initCost : Charge}

abbrev SignedHost (A B C : Edge N) :=
  Host (padSize N (height (encode A B C))) (Option (Coord N))

def signedDepth (A B C : Edge N) := 28 * height (encode A B C)
def signedK (A B C : Edge N) := Signed.precision (height (encode A B C))

variable {hN : 0 < N} {A B C : Edge N} {M : SignedHost A B C}
  {ρ : PMF (Draw (Walk.signedTrial hN A B C).bits)} {μ : PMF (Exit (Option (Coord N)))}

/-- The depth factor pays for the four groups of seven decisions in
each bit position. Every supported exit has a physical history. -/
abbrev SignedRun (Z : Program) (T : ℕ → ℕ)
    (hN : 0 < N) (A B C : Edge N) (M : SignedHost A B C) (s : State) (initCost : Charge)
    (ρ : PMF (Draw (Walk.signedTrial hN A B C).bits)) (μ : PMF (Exit (Option (Coord N)))) :=
  Trial M Z T (signedK A B C) (Walk.signedTrial hN A B C) s initCost (signedDepth A B C) ρ μ

theorem execute_signed (calls : Signed.Calls Z T) (sim : Connectors M Z T (signedK A B C))
    (initial : Initial M (Walk.signedTrial hN A B C) s initCost ρ) :
    ∃ μ, SignedRun Z T hN A B C M s initCost ρ μ :=
  execute_trial calls sim initial (Walk.signed_legal hN A B C) (Walk.signed_query_bound hN A B C)

/-- Exact physical output law, with the path checks included in the event. -/
theorem signed_mass (h : SignedRun Z T hN A B C M s initCost ρ μ) (out : Option (Coord N)) :
    μ.toOuterMeasure {x | Endpoint M s (M.budget.trial initCost (signedDepth A B C)) x ∧
      M.output x = out} = Signed.law Z T hN A B C out := by
  have law : (Walk.signedTrial hN A B C).eval
      (Signed.oracle Z T _ (signedK A B C)) = Signed.law Z T hN A B C := rfl
  rw [← law]
  exact h.mass out

theorem signed_abort (h : SignedRun Z T hN A B C M s initCost ρ μ) :
    μ.toOuterMeasure {x | M.output x = none} = Signed.law Z T hN A B C none := by
  have law : μ.map M.output = Signed.law Z T hN A B C := h.readLaw
  rw [← law, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- The probability is measured at the live physical return. It includes
the clock, peak, frame and result representation in the success event. -/
theorem signed_hit (calls : Signed.Calls Z T) (h : SignedRun Z T hN A B C M s initCost ρ μ) :
    let p := decode hN (minimum (encode A B C) 0)
    Walk.First A B C p ∧ (2 : ℝ≥0∞) / 3 ≤ μ.toOuterMeasure
      {x | Endpoint M s (M.budget.trial initCost (signedDepth A B C)) x ∧
        M.output x = some p} := by
  intro p
  obtain ⟨first, hit⟩ := calls.hit hN A B C
  refine ⟨first, ?_⟩
  rw [signed_mass h, ← ENNReal.toReal_le_toReal (by finiteness)
    ((Signed.law Z T hN A B C).apply_ne_top _)]
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using hit

/-- Caller-facing single-block theorem. No restriction is placed on the
contents of an incorrect solver reply or the next instruction of the host. -/
theorem signed_block (calls : Signed.Calls Z T) (sim : Connectors M Z T (signedK A B C))
    (initial : Initial M (Walk.signedTrial hN A B C) s initCost ρ) :
    let h := height (encode A B C)
    let p := decode hN (minimum (encode A B C) 0)
    let cap := M.budget.trial initCost (28 * h)
    ∃ μ : PMF (Exit (Option (Coord N))),
      SignedRun Z T hN A B C M s initCost ρ μ ∧
      Segment M.program s cap.ticks μ ∧
      μ.map Exit.value = Signed.law Z T hN A B C ∧ μ.map M.output = Signed.law Z T hN A B C ∧
      Walk.First A B C p ∧
      (2 : ℝ≥0∞) / 3 ≤ μ.toOuterMeasure {x | Endpoint M s cap x ∧ M.output x = some p} ∧
      (∀ x ∈ μ.support, Endpoint M s cap x ∧
        x.state.time ≤ s.time + initCost.time + 28 * h * M.budget.nodeTime + M.budget.leaf.time ∧
        x.state.peak ≤ s.peak + 2 * (x.state.time - s.time)) ∧
      ∀ fuel ≥ cap.ticks, run M.program fuel s =
        μ.bind (fun x => run M.program (fuel - x.ticks) x.state) := by
  intro h p cap
  obtain ⟨μ, exec⟩ := execute_signed calls sim initial
  obtain ⟨first, hit⟩ := signed_hit calls exec
  refine ⟨μ, exec, exec.physical, exec.marginal, exec.readLaw, first, hit, ?_, exec.resume⟩
  intro x hx
  have ep := exec.valid x hx
  refine ⟨ep, ?_, ep.elapsed⟩
  simp only [Nat.add_assoc]
  exact ep.clock

#print axioms execute_signed
#print axioms signed_mass
#print axioms signed_abort
#print axioms signed_hit
#print axioms signed_block

end CVPRelease.Adaptive
