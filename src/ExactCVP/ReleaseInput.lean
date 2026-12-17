import ReleaseSpec
import ExactCVP.Relay
import CVPBase.Encoding.Input
import ExactCVP.ReleaseInputFraming

/-!
# Public CVP input on the LinftySVP RAM

Use `cvp_run` for a host with the loader at zero, or `cvp_append` for a literal
suffix. The initial state is `init (loadBits (Spec.cvpBits B t))`. The law
stops immediately before the instruction at 88 and all its clocks carry over.
`cvp_uniform` chooses the duration and entire return state before the host.
`cvp_placed` also works at a nonzero entry with accumulated counters.

The returned `Resident` gives the header, table and protected input. Its
`basis_pair` and `target_pair` projections expose individual numerator and
denominator cells. The machine checks field framing only. The dimension
interpretation is proved for the public encoding, with no rank condition.

For other inputs use `encode_run`, `truncated_run` and `all_inputs`. The
`Counted` witness locates the fixed `countText` inside the raw run at 86.
For structured continuations use `Returned.then_runs`. In particular,
`setup_run` links the optional fixed `layoutText` at 88 and returns at 95.
-/

namespace CVPRelease.Input

open CVPBase CVPBase.Encoding CVPBase.RAM
open Spec (Basis cvpBits)

variable {m n : ℕ} {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}

/-- Return to any caller at the actual resolved address. -/
theorem cvp_placed (B : Basis m n) (t : Fin m → ℚ)
    (place : LinftySVP.Algorithm.Structured.At P s.pc (code s.pc))
    (mem : s.mem = LinftySVP.Algorithm.loadBits (cvpBits B t)) (live : s.halted = false) :
    ∃ j z, Returned P s (cvpBits B t) [] (fields B t) j z ∧ Resident B t z.mem := by
  obtain ⟨j, z, h⟩ := placed_run (fs := (fields B t).map Signed.ofInt)
    (tail := []) place mem live (by rw [List.append_nil]; rfl) (Or.inl rfl)
  rw [integers_ofInt] at h
  exact ⟨j, z, h, resident_of_result h.result⟩

/-- The return state, including its sparse peak, is independent of the suffix. -/
theorem cvp_uniform (B : Basis m n) (t : Fin m → ℚ) :
    ∃ j z, Resident B t z.mem ∧
      ∀ P : LinftySVP.Algorithm.Program, LinftySVP.Algorithm.Structured.At P 0 loader →
        Loaded P (cvpBits B t) [] (fields B t) j z ∧
        Counted P (cvpBits B t) (fields B t) j z := by
  obtain ⟨j, z, hosts⟩ := uniform_encode (fields B t)
  have h := hosts loader (LinftySVP.Algorithm.Structured.At.self loader)
  have fit : (fields B t).length ≤ (cvpBits B t).length := by
    rw [fields_length]
    have := fields_count_le B t
    omega
  exact ⟨j, z, resident_of_result h.result, fun P place =>
    ⟨hosts P place, count_in_loader h fit place⟩⟩

/-- Main raw-input theorem. The bounds concern the same live state as the
observed integer table and saved tags. The last equality starts a fresh PMF
at this state for every additional fuel, without resetting either counter. -/
theorem cvp_run (place : LinftySVP.Algorithm.Structured.At P 0 loader)
    (B : Basis m n) (t : Fin m → ℚ) :
    let xs := cvpBits B t
    ∃ j z, Loaded P xs [] (fields B t) j z ∧ Resident B t z.mem ∧
      Counted P xs (fields B t) j z ∧
      LinftySVP.Algorithm.run P j (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)) =
        PMF.pure z ∧ z.pc = 88 ∧ z.halted = false ∧
      IntegerInput.observe z.mem = fields B t ∧
      Relocate.observe (Relocate.base xs.length) z.mem = xs ∧
      j ≤ 20 * xs.length + 37 ∧ z.time ≤ 8880 * (xs.length + 1)^2 ∧
      z.peak ≤ 17763 * (xs.length + 1)^2 ∧
      ∀ fuel, LinftySVP.Algorithm.execute P xs (j + fuel) =
        LinftySVP.Algorithm.run P fuel z := by
  intro xs
  obtain ⟨j, z, resident, hosts⟩ := cvp_uniform B t
  obtain ⟨h, counted⟩ := hosts P place
  obtain ⟨_, time, peak⟩ := Loaded.bounds h
  exact ⟨j, z, h, resident, counted, h.law, h.pc, h.live, h.read.1, h.read.2, h.duration, time, peak,
    Loaded.execute_add h⟩

/-- Literal concatenation requires no placement premise. Branches in the
caller's suffix use their final absolute addresses. -/
theorem cvp_append (rest : LinftySVP.Algorithm.Program) (B : Basis m n) (t : Fin m → ℚ) :
    let P := loader ++ rest
    let xs := cvpBits B t
    ∃ j z, Loaded P xs [] (fields B t) j z ∧ Resident B t z.mem ∧
      z.pc = 88 ∧ z.halted = false ∧ j ≤ budget xs.length ∧ z.time ≤ budget xs.length ∧
      z.peak ≤ budget xs.length ∧ ∀ fuel, LinftySVP.Algorithm.execute P xs (j + fuel) =
        LinftySVP.Algorithm.run P fuel z := by
  intro P xs
  obtain ⟨j, z, h, resident, _⟩ := cvp_run (loader_at rest) B t
  obtain ⟨steps, time, peak⟩ := Loaded.bounds h
  exact ⟨j, z, h, resident, h.pc, h.live, steps, time.trans (Nat.mul_le_mul_right _ (by decide :
    8880 ≤ 17763)), peak, Loaded.execute_add h⟩

end CVPRelease.Input

#print axioms CVPRelease.Input.loader
#print axioms CVPRelease.Input.code_clean
#print axioms CVPRelease.Input.lower_raiseProgram
#print axioms CVPRelease.Input.raise_lower
#print axioms CVPRelease.Input.budget_rate
#print axioms CVPRelease.Input.cvp_placed
#print axioms CVPRelease.Input.cvp_uniform
#print axioms CVPRelease.Input.cvp_run
#print axioms CVPRelease.Input.cvp_append
