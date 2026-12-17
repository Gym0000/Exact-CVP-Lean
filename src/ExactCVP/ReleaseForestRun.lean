import ExactCVP.ReleaseForestLoop

/-!
# Computing the repetition count before entering the real back edge

There is no allocated list of tree requests. The top of the reservation
and all counts are the outputs of the 87-instruction arithmetic block.
-/
namespace CVPRelease.ForestLoop
open LinftySVP.Algorithm (Program State Memory)
open FlagImage (Local Stage)
open ForestArgs (Args Input)
open GDD.Prob (iidList)

def program (body : Kernel) (pc : ℕ) :=
  ForestArgs.image pc ++ code body (pc+87)

theorem program_length (body : Kernel) (pc : ℕ) :
    pc + (program body pc).length = donePC body (pc+87) := by
  rw [program,List.length_append,ForestArgs.image_length,← Nat.add_assoc,length]

def price (body : Kernel) (x : Args) (step unit pc : ℕ) :=
  ForestArgs.timeBudget x pc + cost (Batch.fromArgs x) step unit (pc+87) body

variable {x : Args} {P : Program} {body : Kernel} {s u z : State} {step unit : ℕ}

theorem prepare (valid : x.Valid) (high : 265 ≤ x.f) (input : Input x s.mem)
    (fresh : Guest.Clean x.f s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (ForestArgs.image s.pc)) (step : ℕ) :
    ∃ u, Local P s u (ForestArgs.timeBudget x s.pc) ∧
      AtPC (Batch.fromArgs x) s.mem step (s.pc+87) x.reps [] u := by
  obtain ⟨u,r⟩ := ForestArgs.placed site live valid input
  have tail : Guest.Clean x.frontier u.mem := by
    intro i hi
    have le : x.f ≤ i := (Nat.le_add_right ..).trans hi
    exact (r.high _ (by omega)).trans (fresh _ le)
  have h := Ready.boot x valid high r.result.toHeader tail r.live step
  have mem : u ∈ (LinftySVP.Algorithm.run P (ForestArgs.ticks x) s).support := by rw [r.law];simp
  refine ⟨u,⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem r.live).trans r.time),r.law⟩,
    r.time,r.live⟩,r.pc,h.live,h.high,h.header,h.control,⟨?_,?_⟩,h.clean,h.count,h.room,h.low,h.top⟩
  · exact fun i lo hi => r.frame _ (by rw [ForestArgs.mem_writes];omega)
  · exact fun i lo _ => r.high i lo

theorem launch (valid : x.Valid) (high : 265 ≤ x.f) (input : Input x s.mem)
    (fresh : Guest.Clean x.f s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program body s.pc))
    {p : PMF (List (Batch.fromArgs x).Row)}
    (tree : Single P (Batch.fromArgs x) s.mem step unit (s.pc+87) body p) :
    ∃ μ, Stage P s (price body x step unit s.pc) ((iidList p x.reps).map List.flatten)
      (AtPC (Batch.fromArgs x) s.mem step (s.pc+(program body s.pc).length) 0) μ ∧
      μ.map (fun e => AppendRoots.readback (Batch.fromArgs x).n e.state.mem) =
        (iidList p x.reps).map List.flatten := by
  rw [program_length]
  unfold program at site
  obtain ⟨u,setup,entry⟩ := prepare valid high input fresh live (Compile.placed_left site) step
  have more := Compile.placed_right site
  rw [ForestArgs.image_length] at more
  obtain ⟨μ,run,_⟩ := execute more tree entry
  obtain ⟨ν,all⟩ := run.before setup
  refine ⟨ν,all,?_⟩
  change _ = (iidList p (Batch.fromArgs x).count).map List.flatten
  rw [← all.law,PMF.map,PMF.map]
  exact CVPRelease.Flow.bind_on fun y hy => congrArg PMF.pure (all.post y hy).1.2.control.read

#print axioms program
#print axioms program_length
#print axioms prepare
#print axioms launch
end CVPRelease.ForestLoop
