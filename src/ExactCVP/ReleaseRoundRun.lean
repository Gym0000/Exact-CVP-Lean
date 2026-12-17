import ExactCVP.ReleaseRoundVisit

/-! # A paid trial loop on the actual chronological request stream -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State)
open TurnTable (Request)
open Spec (Coeff)
open FlagImage (Local Stage)
open OnlineLimit (improve)
variable {m n : ℕ}

def costAll (r : Core m n) (b : Branches) (pc D H : ℕ) :=
  27 + TrialFold.bill (fees r b pc D H) r.refs.xs.length r.refs.ys.length r.refs.N

noncomputable def actions (r : Core m n) :=
  TurnTable.actions r.source (GridArgs.directCall r.B r.t RecPlan.fair r.source)
    (fun u => GridArgs.hotTrial r.B r.t RecPlan.fair r.source r.search
      (GridArgs.margin r.source u)) 0

noncomputable def law (r : Core m n) :=
  (FirstFold.seqP (actions r)).map (CleanList.choose r.B r.t)

variable {r : Core m n} {b : Branches} {s z v : State} {P : Program}
    {pc d F D H : ℕ} {rs : List Request} {x : Option (Coeff n)}

theorem implementation (base : Base r) (loc : Sites P b pc) (calls : Calls P r b pc D H) :
    (TrialFold.plan P r.B r.t r.source r.source r.search (fees r b pc D H)
      (Ready r pc) (End r b pc)).Implementation :=
  ⟨fun _ _ h => close base loc h,fun _ _ _ _ h => visit base loc calls h⟩

theorem execute (h : Start r pc s) (site : Guest.Placed P pc (program b pc))
    (table : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N d
      r.source) (calls : Calls P r b pc D H) :
    ∃ μ, Stage P s (costAll r b pc D H) (law r) (End r b pc) μ := by
  have place := sites site
  obtain ⟨z,mv,entry⟩ := boot h place
  have eq : TurnTable.read r.source = r.script := table.read_eq
  rw [← eq] at entry
  obtain ⟨ν,run⟩ := TrialFold.execute P r.B r.t r.source r.source r.search
    (fees r b pc D H) (Ready r pc) (End r b pc) (implementation h.base place calls)
    z entry table
  exact run.before mv

theorem handoff (h : Start r pc s) (site : Guest.Placed P pc (program b pc))
    (table : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N d
      r.source) (calls : Calls P r b pc D H) :
    ∃ μ, Stage P s (costAll r b pc D H) (law r)
      (SearchFork.reached (pc+(program b pc).length) r.inputLength r.top.size r.change) μ := by
  rw [← done_eq]
  exact execute h site table calls

#print axioms implementation
#print axioms execute
#print axioms handoff
end CVPRelease.RoundImage
