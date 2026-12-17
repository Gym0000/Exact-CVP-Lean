import ExactCVP.ReleaseRootReturnForest

/-! # End-to-end laws for the original forest concatenation -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

open ForestArgs (Args)
open ForestLoop (Kernel)

def forestHot (body : Kernel) := link body hot
def forestCold (body : Kernel) := link body cold

theorem endPC (body : Kernel) (pc : ℕ) :
    pc + (forestHot body pc).length = returnPC body pc + 836 ∧
    pc + (forestCold body pc).length = returnPC body pc + 986 := by
  simp only [forestHot,forestCold,link_length,hot_length,cold_length,and_self]

variable {x : Args} {m H k unit : ℕ} {P : Program} {s : State}
    {D : Data m (Batch.fromArgs x).n} {body : Kernel}
    {p : PMF (List (Batch.fromArgs x).Row)}

/-- The measured ordered output has exactly the pushforward law of the
independent chronological forest, with the original high frame and gap. -/
theorem full_hot (h : Original x D H s)
    (pl : Guest.Placed P s.pc (forestHot body s.pc))
    (tree : Tree x D H k unit P s body p) :
    ∃ z μ ν, Forest x D H k unit P s z body p μ ∧
      Stage P s (fee H D.width + (ForestLoop.price body x k unit (s.pc+46) +
        hotBudget (t:=Batch.fromArgs x) D H k μ)) ((roots x p).map D.out)
        (Framed H s.mem (HotEnd (t:=Batch.fromArgs x) D H P z.mem (returnPC body s.pc) μ)) ν ∧
      ν.map (fun y => TrimRAM.readRows (Batch.fromArgs x).n y.state.mem) =
        (roots x p).map D.out := by
  obtain ⟨z,μ,f,loc⟩ := launch (tail:=hot) h pl tree
  obtain ⟨ν,r,_⟩ := after_hot f.saved.stored h.base f.paid loc
  obtain ⟨ξ,paid⟩ := prepend f.saved r (fun _ _ a => a.high)
  exact ⟨z,μ,ξ,f,paid,decoded paid (fun u => TrimRAM.readRows (Batch.fromArgs x).n u.mem)
    (fun _ _ a => a.1.read)⟩

/-- The actual coefficient at the returned pointer has the solve law,
including the zero answer when no row survived. -/
theorem full_cold (h : Original x D H s)
    (pl : Guest.Placed P s.pc (forestCold body s.pc))
    (tree : Tree x D H k unit P s body p) :
    ∃ z μ ν, Forest x D H k unit P s z body p μ ∧
      Stage P s (fee H D.width + (ForestLoop.price body x k unit (s.pc+46) +
        coldBudget (t:=Batch.fromArgs x) D H k μ)) ((roots x p).map D.answer)
        (Framed H s.mem (ColdEnd (t:=Batch.fromArgs x) D H P z.mem (returnPC body s.pc) μ)) ν ∧
      ν.map (fun y => winner (Batch.fromArgs x).n y.state.mem) =
        (roots x p).map D.answer := by
  obtain ⟨z,μ,f,loc⟩ := launch (tail:=cold) h pl tree
  obtain ⟨ν,r,_⟩ := after_cold f.saved.stored h.base f.paid loc
  obtain ⟨ξ,paid⟩ := prepend f.saved r (fun _ _ a => a.high)
  exact ⟨z,μ,ξ,f,paid,decoded paid (fun u => winner (Batch.fromArgs x).n u.mem)
    (fun _ _ a => a.1.read)⟩

#print axioms forestHot
#print axioms forestCold
#print axioms full_hot
#print axioms full_cold

end CVPRelease.RootReturn
