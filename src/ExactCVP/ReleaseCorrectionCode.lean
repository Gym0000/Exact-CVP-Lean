import ExactCVP.ReleaseInput
import ExactCVP.ReleaseLists
import CVP.ResidentList
import CVP.ResidentLoop
import Mathlib

namespace CVPRelease.Correction

/-- Resident correction at its final absolute entry on the public RAM. -/
def code (e : ℕ) : LinftySVP.Algorithm.Program := Input.raiseProgram (CVP.ResidentFuel.code e)

@[simp] theorem code_length (e : ℕ) : (code e).length = 120 := by simp [code]

theorem placed {P : LinftySVP.Algorithm.Program} {e : ℕ}
    (h : LinftySVP.Algorithm.Structured.At P e (code e)) :
    CVPMachine.Algorithm.Structured.At (Pilot.Relay.lower P) e (CVP.ResidentFuel.code e) := by
  rw [← Input.lower_raiseProgram (CVP.ResidentFuel.code e)]
  exact Input.lower_placement h

end CVPRelease.Correction

#print axioms CVPRelease.Correction.code
#print axioms CVPRelease.Correction.placed
#print axioms CVP.ResidentFuel.code
#print axioms CVP.ResidentFuel.loop
