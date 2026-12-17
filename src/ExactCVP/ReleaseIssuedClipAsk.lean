import ExactCVP.ReleaseIssuedClipPrice

/-! # The issued arm of a legal movement experiment -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Program State WellFormed)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Call)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {m n p b q r z o height u : ℕ} {A : Basis m n} {c : Call m n}
  {tape : NetTape.Tape n height} {e : ℤ} {X : Mat m n} {H S : Program}
  {s : State} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Coeff n))}
  {τ : CVP.Parameters.Cost} {ρ : ℝ}

theorem Run.answer (h : Run H S s b q r p z o u e X A c (τ n (length c)) μ ν) :
    ν.map (fun v => output n v.state.mem) =
      (NetTape.answer (NetCall.service S τ) (.ask c)).map (Moves.clip A u) := by
  rw [h.memoryLaw]
  change _ = ((NetCall.service S τ c.query).map c.decode).map (Moves.clip A u)
  simp only [NetCall.service,PMF.map_comp,Function.comp_def,Issued.finish_eq,length]

/-- Prepared requests discharge the wire-rank and execution hypotheses.
All layout facts and all six extra registers refer to the state before
the first instruction of the issued program. -/
theorem acceptance (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A height tape = .ask c)
    (planned : MovePlan.Output A q s.mem (.ask c))
    (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem)
    (args : QueryRAM.Args b q r m n e s.mem) (left : Edge.TableAt s.mem b X)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (base : s.mem 204 = (p : ℤ)) (matrix : s.mem 226 = (q : ℤ)) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (program s.pc S)) :
    ∃ μ ν, Issued.Answered H S s b q r p e X A height c (Rect.cost hs) μ ∧
      Run H S s b q r p z o u e X A c (Rect.cost hs n (length c)) μ ν := by
  obtain ⟨μ,h⟩ := Issued.acceptance hs full ask planned lay.toLayout args left pos rep
    base matrix clean live well site.left
  obtain ⟨ν,joined⟩ := join h.execution lay reserve rep site
  exact ⟨μ,ν,h,joined⟩

end CVPRelease.IssuedClip
