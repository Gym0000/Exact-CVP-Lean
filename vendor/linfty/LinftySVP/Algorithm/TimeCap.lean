module

public import LinftySVP.Algorithm.SpaceFromTime
public import LinftySVP.Algorithm.Specification
public import FastersvpLean.GDD26.A4MathCompletion

@[expose] public section


/-!
# Certified observation fuel from actual charged time

Every public RAM step whose result is still running pays at least one unit.
An out-of-code halt can cost zero, so a relative charged-time bound `T` gives
the observation fuel `T + 1`. The complete state law is unchanged; neither
randomness nor only the output projection is being approximated.

The normalized certificates below reuse their original program, correctness,
and actual resource bounds. An observation bound is semantic metadata, not a
machine instruction: computing and storing a private interpreter's runtime cap
is still a separate, charged implementation obligation.
-/

noncomputable section

namespace LinftySVP.Algorithm

/-- Any supported run prefix extends to a supported path of a chosen total
fuel. No positive lower bound on path probability is required. -/
theorem run_support_extend (P : Program) {prefixFuel total : ℕ} (s u : State)
    (hle : prefixFuel ≤ total) (hu : u ∈ (run P prefixFuel s).support) :
    ∃ t ∈ (run P total s).support,
      t ∈ (run P (total - prefixFuel) u).support := by
  obtain ⟨t, ht⟩ := (run P (total - prefixFuel) u).support_nonempty
  refine ⟨t, ?_, ht⟩
  have htotal : total = prefixFuel + (total - prefixFuel) := by omega
  rw [htotal, run_add]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨u, hu, ht⟩

namespace SubroutineCertificate

end SubroutineCertificate

end LinftySVP.Algorithm

namespace LinftySVP.Literature

open Algorithm

namespace PolynomialSubroutine

end PolynomialSubroutine

end LinftySVP.Literature
