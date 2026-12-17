import ExactCVP.ReleaseAuxWalk
import ExactCVP.ReleaseGaussRAMTrace
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseFreshBridge
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseRelocForestTests

/-!
# Physical relocation of the forest kernels

* `Relocatable`, `Label` and `chain` are the compositional interface.
  `loop_code` and `loop_program` cover the two forms of the existing loop.
* `forest_switch` and `switch_installed` handle both modes and both arms.
  `layer_original` and `original_sites` give the original-rank instance.
* `map_body` and `text_body_map` identify the absolute assembly.
  `body_placed_iff` decomposes a single installation on an arbitrary host.
  `Sites.entries`, `Sites.jumps` and `exit_labels` give the internal labels.
* `installed_runs` and `projected_handoff` consume supplied library runs.
  `execute`, `execute_from_outputs` and `execute_then` use the actual walk.
  `run_with_caller` exposes the bill, frame, next fetch and resumption.
* `guarded_sites`, `initialized_sites` and `main_sites` apply the same
  relocation law under outer placements.

The earlier 1082 instructions are a parameter throughout. No computation
or control-flow behavior is assumed for them in the placement theorems.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open Spec (Basis Coeff)
open ForestArgs (Args)
open ForestLoop (Batch cursor)
open ForestSwitch (Children)
open AuxFinish (Problem Done)
open FreshForest (Ports)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open Guest (Placed)
open GaussRAM (relocate)

variable {earlier : Program}

/-- The common left-associated presentation of the origin list, with
the exact absolute words and size of its installation. -/
theorem relocate_body (size : earlier.length = 1082) (base : ℕ) :
    let code := earlier ++ AuxChart.program 1082 ++ AuxPublish.program 1305 ++ AuxWalk.program 1353
    code.map (relocate base) =
      earlier.map (relocate base) ++ AuxChart.program (base + 1082) ++
        AuxPublish.program (base + 1305) ++ AuxWalk.program (base + 1353) ∧
    (code.map (relocate base)).length = 5013 := by
  intro code
  have eq : code = origin earlier := by
    rw [origin_eq size]
    simp only [code, List.append_assoc]
  rw [eq, List.length_map, origin_length size, map_body size]
  simp only [List.append_assoc, and_self]

/-- A host may end exactly at the return label. The formula for every
subsequent fetch also covers an arbitrary caller continuation. -/
theorem physical_installation (size : earlier.length = 1082) (before rest : Program) :
    let base := before.length
    let P := before ++ ((origin earlier).map (relocate base) ++ rest)
    Sites P base earlier ∧
    P.length = base + 5013 + rest.length ∧
    P[base]? = earlier[0]?.map (relocate base) ∧
    P[base + 1353]? = some (.jmpPos 150 (base + 2636)) ∧
    ForestSwitch.exitPC false (base + 1353) = base + 4528 ∧
    P[base + 4528]? = some (.const 20 8) ∧
    (∀ j, P[base + 5013 + j]? = rest[j]?) := by
  intro base P
  have loc : Sites P base earlier := body_sites size (place_between before _ rest)
  obtain ⟨_, _, walk, _, _, finish⟩ := loc.entries
  refine ⟨loc, ?_, loc.entry_fetch size, walk, (exit_labels base).2.2.1, finish,
    host_boundary before rest size⟩
  rw [show P = before ++ ((origin earlier).map (relocate base) ++ rest) from rfl,
    List.length_append, List.length_append, List.length_map, origin_length size, Nat.add_assoc]

variable {m : ℕ} {x : Args} {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
  {Q : ℚ} {xs : Children x A Q} {D : Problem m (15*x.d+x.tail)} {b : Ports}
  {s : State} {P : Program} {entry : ℕ} {μ : PMF (Exit (List (Coeff (15*x.d+x.tail))))}

/-- Endpoint frame of the stochastic call. The protected low bank and
all older high words survive. At and above the returned frontier the
original and final tails agree. This is an endpoint statement only. -/
theorem WalkResult.frame (w : WalkResult P s entry x A t Q xs D b μ)
    (input : WalkInput x A t Q xs D b s)
    (e : Exit (List (Coeff (15*x.d+x.tail)))) (he : e ∈ μ.support) :
    SameOutside (Finset.range 150 ∪ Finset.Ico 160 257 ∪ Finset.Ico x.f (cursor e.state))
      s.mem e.state.mem := by
  have done := (w.stage.post e he).1
  intro i away
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at away
  by_cases old : i < x.f
  · by_cases low : i < 160
    · exact done.kept.stable i (by omega) low
    · exact done.kept.old i (by omega) old
  · exact (done.clean i (by omega)).trans (input.clean i (by omega)).symm

/-- Execute only the walk from its installed entry. The caller chooses
both surrounding lists. The same state that realizes the output law is
charged at actual instruction prices and handed to the continuation. -/
theorem run_with_caller (size : earlier.length = 1082) (before rest : Program)
    (start : s.pc = before.length + 1353) (input : WalkInput x A t Q xs D b s) :
    let base := before.length
    let host := before ++ ((origin earlier).map (relocate base) ++ rest)
    let budget := AuxWalk.price x A t Q xs D b host.length (base + 1353)
    let ans := AuxWalk.raw x A t Q xs
    let batch := Batch.fromArgs x
    let inc := ForestSwitch.step x A t Q xs
    ∃ μ, Stage host s budget (ans.map D.select) (Done batch D s.mem inc (base + 5013)) μ ∧
      μ.map (AuxFinish.readPair batch.n) = ans.map (fun rs => (rs, D.select rs)) ∧
      (∀ e ∈ μ.support, e.state.pc = base + 5013 ∧ e.state.halted = false ∧
        host[e.state.pc]? = rest[0]? ∧ Placed host e.state.pc rest ∧
        SameOutside (Finset.range 150 ∪ Finset.Ico 160 257 ∪ Finset.Ico x.f (cursor e.state))
          s.mem e.state.mem ∧ Bill host s e.state e.ticks budget) ∧
      ∀ fuel ≥ budget, run host fuel s = μ.bind (fun e => run host (fuel - e.ticks) e.state) := by
  intro base host budget ans batch inc
  obtain ⟨loc, _, _, _, _, _, tail⟩ := physical_installation size before rest
  obtain ⟨ν, w⟩ := input.run start loc.walk
  refine ⟨ν, w.stage, w.joint, ?_, w.resume⟩
  intro e he
  obtain ⟨endp, live, _⟩ := w.returned e he
  have next : e.state.pc = base + 5013 := endp
  exact ⟨next, live, by rw [next]; exact tail 0, by
    rw [next]
    exact fun j _ => tail j, w.frame input e he, w.paid e he⟩

#print axioms chain
#print axioms wrapped
#print axioms auxiliary
#print axioms body
#print axioms origin
#print axioms relocate_body
#print axioms physical_installation
#print axioms WalkResult.frame
#print axioms run_with_caller

end CVPRelease.RelocForest
