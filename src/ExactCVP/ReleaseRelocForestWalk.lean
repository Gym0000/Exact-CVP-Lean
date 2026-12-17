import ExactCVP.ReleaseRelocForestRuns

/-!
# The charged walk and its continuation

The walk starts on the caller's live state. Both readbacks, the elapsed
time, the supported machine path, and the PC used by the next component
refer to the same exit. No run at address zero is used.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program State run)
open Spec (Basis Coeff)
open ForestArgs (Args emitArgs)
open ForestLoop (Kernel Batch)
open ForestSwitch (Children)
open FreshForest (Ports reader)
open AuxFinish (Problem Done)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open Guest (Placed)
open GaussRAM (relocate)
open CVP

variable {m : ℕ}

/-- Data hypotheses of the existing walk. The saved descriptor implies
the lower bound on the free pointer. Only a nonempty list needs a reader. -/
structure WalkInput (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) (D : Problem m (15*x.d+x.tail)) (b : Ports)
    (s : State) : Prop where
  valid : x.Valid
  index : x.i = (Projector.step A Q x.n).index
  input : ForestArgs.Input x s.mem
  clean : Guest.Clean x.f s.mem
  count : s.mem 150 = (xs.length : ℤ)
  table : ∀ h : 0 < xs.length,
    FreshForest.Shared false (Batch.fromArgs x) b (reader x A t Q xs h) s.mem
  saved : D.Saved (x.f - 8) s.mem
  live : s.halted = false

/-- The complete placed walk contract with the absolute entry and the
length of the enclosing program in the price. -/
structure WalkResult (P : Program) (s : State) (entry : ℕ) (x : Args)
    (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (Q : ℚ) (xs : Children x A Q)
    (D : Problem m (15*x.d+x.tail)) (b : Ports)
    (μ : PMF (Exit (List (Coeff (15*x.d+x.tail))))) : Prop where
  pc : s.pc = entry
  stage : Stage P s (AuxWalk.price x A t Q xs D b P.length entry)
    ((AuxWalk.raw x A t Q xs).map D.select)
    (Done (Batch.fromArgs x) D s.mem (ForestSwitch.step x A t Q xs) (entry + 3660)) μ
  joint : μ.map (AuxFinish.readPair (15*x.d+x.tail)) =
    (AuxWalk.raw x A t Q xs).map (fun rs => (rs, D.select rs))
  paid : ∀ e ∈ μ.support,
    Bill P s e.state e.ticks (AuxWalk.price x A t Q xs D b P.length entry)

variable {x : Args} {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
  {Q : ℚ} {xs : Children x A Q} {D : Problem m (15*x.d+x.tail)} {b : Ports}
  {s : State} {P earlier : Program} {pc base entry : ℕ}
  {μ : PMF (Exit (List (Coeff (15*x.d+x.tail))))}

theorem WalkInput.run (h : WalkInput x A t Q xs D b s) (start : s.pc = entry)
    (site : Placed P entry (AuxWalk.program entry)) :
    ∃ μ, WalkResult P s entry x A t Q xs D b μ := by
  subst entry
  have high : 265 ≤ x.f := h.saved.high.trans (Nat.sub_le ..)
  obtain ⟨ν, stage, joint⟩ := AuxWalk.execute h.valid h.index high h.input h.clean
    h.count h.table h.saved h.live site
  refine ⟨ν, rfl, stage, joint, ?_⟩
  intro e he
  obtain ⟨done, bound⟩ := stage.post e he
  exact bill_of_support (stage.segment.physical e he) done.live bound

/-- An already resolved walk can be moved from any source PC. -/
theorem walk_installed (h : WalkInput x A t Q xs D b s) (start : s.pc = base + pc)
    (site : Placed P (base + pc) ((AuxWalk.program pc).map (relocate base))) :
    ∃ μ, WalkResult P s (base + pc) x A t Q xs D b μ :=
  h.run start (aux_walk.placed site)

/-- Eliminate the single placement hypothesis for the linked body. -/
theorem execute (size : earlier.length = 1082)
    (site : Placed P base ((origin earlier).map (relocate base)))
    (start : s.pc = base + 1353) (h : WalkInput x A t Q xs D b s) :
    ∃ μ, WalkResult P s (base + 1353) x A t Q xs D b μ :=
  h.run start (body_sites size site).walk

theorem WalkResult.returned (w : WalkResult P s entry x A t Q xs D b μ)
    (e : Exit (List (Coeff (15*x.d+x.tail)))) (he : e ∈ μ.support) :
    e.state.pc = entry + 3660 ∧ e.state.halted = false ∧
    e.state ∈ (run P e.ticks s).support ∧
    e.ticks ≤ AuxWalk.price x A t Q xs D b P.length entry ∧
    e.state.time ≤ s.time + AuxWalk.price x A t Q xs D b P.length entry := by
  obtain ⟨done, bound⟩ := w.stage.post e he
  exact ⟨done.pc_eq, done.live, w.stage.segment.physical e he,
    w.stage.segment.bounded e he, bound⟩

/-- Resume on the same host with the exact unused fuel on each branch. -/
theorem WalkResult.resume (w : WalkResult P s entry x A t Q xs D b μ)
    (fuel : ℕ) (enough : AuxWalk.price x A t Q xs D b P.length entry ≤ fuel) :
    run P fuel s = μ.bind (fun e => run P (fuel - e.ticks) e.state) :=
  w.stage.segment.resume fuel enough

/-- The continuation can itself have absolute jumps. It is linked at the
origin boundary before the whole list is mapped once. -/
theorem execute_then {next : Kernel} (hn : Relocatable next) (size : earlier.length = 1082)
    (site : Placed P base ((origin earlier ++ next 5013).map (relocate base)))
    (start : s.pc = base + 1353) (h : WalkInput x A t Q xs D b s) :
    ∃ μ, WalkResult P s (base + 1353) x A t Q xs D b μ ∧
      ∀ e ∈ μ.support, e.state.pc = base + 5013 ∧ e.state.halted = false ∧
        Placed P e.state.pc (next e.state.pc) ∧
        Bill P s e.state e.ticks (AuxWalk.price x A t Q xs D b P.length (base + 1353)) := by
  rw [List.map_append, ← hn base 5013] at site
  obtain ⟨loc, tail⟩ := continuation size site
  obtain ⟨ν, w⟩ := h.run start loc.walk
  refine ⟨ν, w, ?_⟩
  intro e he
  obtain ⟨last, live, _⟩ := w.returned e he
  have endp : e.state.pc = base + 5013 := last
  exact ⟨endp, live, by rw [endp]; exact tail, w.paid e he⟩

section Published

variable {l i F : ℕ} {d : Problem m (AuxChart.rank l)} {v : State}
  {B : Basis m (AuxChart.rank l)}
  {children : Children (emitArgs d.c.n₀ l i (F+8)) B Q}

/-- At the publisher's actual return the count and frame are inherited.
The publisher already supplies the tail invariant and saved score block. -/
theorem WalkInput.of_published (pub : AuxPublish.Published d F i v s)
    (pos : 0 < d.c.n₀) (idx : i = (Projector.step B Q d.c.n₀).index)
    (count : v.mem 150 = (children.length : ℤ))
    (table : ∀ h : 0 < children.length,
      let arg := emitArgs d.c.n₀ l i (F+8)
      FreshForest.Shared false (Batch.fromArgs arg) b (reader arg B t Q children h) s.mem)
    (live : s.halted = false) :
    WalkInput (emitArgs d.c.n₀ l i (F+8)) B t Q children d b s := by
  have input := pub.input
  rw [congrArg (fun rank => emitArgs d.c.n₀ rank i (F+8))
    (show AuxChart.rank l = l from Nat.zero_add _)] at input
  refine ⟨ForestArgs.emit_valid pos, idx, input, pub.clean,
    (pub.kept.stable 150 le_rfl (by decide)).trans count, table, ?_, live⟩
  change d.Saved (F+8-8) s.mem
  rw [Nat.add_sub_cancel]
  exact pub.saved

/-- Entry from the 48-instruction publisher, with a separate charge for
its actual run. No extra memory initialization occurs between the calls. -/
theorem publish_handoff {d : Problem m l} (loc : Sites P base earlier) (entry : v.pc = base + 1305)
    (src : AuxPublish.Args d F i v.mem) (live : v.halted = false) :
    let budget := AuxPublish.cost d F i (base + 1305) (v.mem 150)
    ∃ s k, run P k v = PMF.pure s ∧ k ≤ budget ∧ Bill P v s k budget ∧
      s.halted = false ∧ s.pc = base + 1353 ∧ AuxPublish.Published d F i v s ∧
      Placed P s.pc (AuxWalk.program s.pc) := by
  intro budget
  have here : Placed P v.pc (AuxPublish.program v.pc) := by rw [entry]; exact loc.publish
  obtain ⟨u, mv, endp, pub⟩ := AuxPublish.execute src live here
  rw [entry] at mv endp
  obtain ⟨k, le, law⟩ := mv.run
  have mem : u ∈ (run P k v).support := by rw [law]; simp
  exact ⟨u, k, law, le, bill_of_support mem mv.live mv.time, mv.live, endp, pub,
    by rw [endp]; exact loc.walk⟩

end Published

#print axioms WalkInput
#print axioms WalkResult
#print axioms WalkInput.run
#print axioms walk_installed
#print axioms execute
#print axioms WalkResult.returned
#print axioms WalkResult.resume
#print axioms execute_then
#print axioms WalkInput.of_published
#print axioms publish_handoff

end CVPRelease.RelocForest
