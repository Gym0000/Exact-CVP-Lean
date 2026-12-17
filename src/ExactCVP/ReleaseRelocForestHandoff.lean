import ExactCVP.ReleaseRelocForestWalk

/-!
# Handoffs at the installed chart and walk

The input to the walk can be recovered from the upstream postconditions.
In particular, the caller need not re-establish the shared reader or a
separate workspace invariant at the new PC.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program State run)
open Spec (Basis Coeff)
open ForestArgs (emitArgs)
open ForestLoop (Batch)
open AuxChart (rank)
open AuxFinish (Problem)
open GramCore (Data Column)
open GramRebase (Represents)
open LayerTables (Context Finished plan)
open PickScan (Fraction)
open Guest (Placed)
open GaussRAM (relocate)
open CVP

variable {m n l i F G f base : ℕ} {P earlier : Program} {s v u z : State}
  {B : Basis m (rank l)} {t : Fin m → ℚ} {Q : ℚ}
  {X : Data m (rank l)} {y : Column m} {D : ℤ} {p : Fraction}

/-- At the relocated chart, the resulting live state is exactly at the
publisher. Only the already established table postcondition is required. -/
theorem chart_handoff {k : ℕ} {xs : List (Coeff (rank l-k))}
    {h : Context (emitArgs n l i F) p G xs.length m k}
    (loc : Sites P base earlier) (entry : v.pc = base + 1082)
    (out : Finished (emitArgs n l i F) X y D k G xs p Q h s v)
    (rep : Represents X y D B t) (full : LinearIndependent ℚ B.col)
    (live : v.halted = false) :
    let a := plan (emitArgs n l i F) p G xs.length m k h
    let budget := AuxChart.cost X y D a.hk a.next (base + 1082)
    ∃ u j, run P j v = PMF.pure u ∧ j ≤ budget ∧ Bill P v u j budget ∧
      u.halted = false ∧ u.pc = base + 1305 ∧ AuxChart.Done B t a.hk a.next v u ∧
      Placed P u.pc (AuxPublish.program u.pc) := by
  intro a budget
  have here : Placed P v.pc (AuxChart.program v.pc) := by rw [entry]; exact loc.chart
  obtain ⟨w, mv, endp, chart⟩ := AuxChart.execute out rep full live here
  rw [entry] at mv endp
  obtain ⟨j, le, law⟩ := mv.run
  have mem : w ∈ (run P j v).support := by rw [law]; simp
  exact ⟨w, j, law, le, bill_of_support mem mv.live mv.time, mv.live, endp, chart,
    by rw [endp]; exact loc.publish⟩

section Reader

variable {d : Problem m (rank l)}
  {xs : List (Coeff (rank l - (Projector.step B Q d.c.n₀).cut.val))}
  {h : Context (emitArgs d.c.n₀ l i F) p G xs.length m (Projector.step B Q d.c.n₀).cut.val}

/-- Recover the child count through the two bank frames. The reader
argument is obtained from the very same completed tables and chart,
conditionally on the list being nonempty. -/
theorem WalkInput.of_outputs
    (out : Finished (emitArgs d.c.n₀ l i F) X y D (Projector.step B Q d.c.n₀).cut.val
      G xs p Q h s v)
    (chart : AuxChart.Done B t h.cut
      (plan (emitArgs d.c.n₀ l i F) p G xs.length m _ h).next v u)
    (endp : f = AuxRows.next (rank l) (Projector.step B Q d.c.n₀).cut.val
      (plan (emitArgs d.c.n₀ l i F) p G xs.length m _ h).next)
    (pub : AuxPublish.Published d f i u z) (rep : Represents X y D B t)
    (full : LinearIndependent ℚ B.col) (pos : 0 < Q) (eq : (p.num : ℚ) / p.den = Q)
    (hn : 0 < d.c.n₀) (idx : i = (Projector.step B Q d.c.n₀).index) (live : z.halted = false) :
    WalkInput (emitArgs d.c.n₀ l i (f+8)) B t Q xs d
      (AuxPublish.ports d.c.n₀ l i F p G xs.length m _ h) z := by
  have count : u.mem 150 = (xs.length : ℤ) :=
    (chart.bank 150 (by decide) (by decide) (by decide)).trans out.keep.2.2
  refine WalkInput.of_published pub hn idx count ?_ live
  intro ne
  let arg := emitArgs d.c.n₀ l i (f+8)
  let ports := AuxPublish.ports d.c.n₀ l i F p G xs.length m _ h
  let a := emitArgs d.c.n₀ l i F
  have shared := AuxPublish.shared out chart endp pub rep full pos eq hn ne
  have depth : a.j = Forest.depth B Q d.c.n₀ := by
    change 24 * Regime.logarithm d.c.n₀ * i - 1 = _
    rw [idx]
    rfl
  have reader :
      TreeHead.reader B h.cut t Q d.c.n₀ i a.j xs ne = FreshForest.reader arg B t Q xs ne := by
    rw [depth]
    exact congrArg (fun j => TreeHead.reader B h.cut t Q d.c.n₀ j
      (Forest.depth B Q d.c.n₀) xs ne) idx
  change FreshForest.Shared false (Batch.fromArgs arg) ports
    (TreeHead.reader B h.cut t Q d.c.n₀ i a.j xs ne) z.mem at shared
  erw [reader] at shared
  exact shared

/-- This execution needs a single placement of the mapped image. The
supplied outputs discharge the walk's data obligations on both branches. -/
theorem execute_from_outputs
    (size : earlier.length = 1082)
    (site : Placed P base ((origin earlier).map (relocate base)))
    (entry : z.pc = base + 1353)
    (out : Finished (emitArgs d.c.n₀ l i F) X y D (Projector.step B Q d.c.n₀).cut.val
      G xs p Q h s v)
    (chart : AuxChart.Done B t h.cut
      (plan (emitArgs d.c.n₀ l i F) p G xs.length m _ h).next v u)
    (endp : f = AuxRows.next (rank l) (Projector.step B Q d.c.n₀).cut.val
      (plan (emitArgs d.c.n₀ l i F) p G xs.length m _ h).next)
    (pub : AuxPublish.Published d f i u z) (rep : Represents X y D B t)
    (full : LinearIndependent ℚ B.col) (pos : 0 < Q) (eq : (p.num : ℚ) / p.den = Q)
    (hn : 0 < d.c.n₀) (idx : i = (Projector.step B Q d.c.n₀).index) (live : z.halted = false) :
    ∃ μ, WalkResult P z (base + 1353) (emitArgs d.c.n₀ l i (f+8)) B t Q xs d
      (AuxPublish.ports d.c.n₀ l i F p G xs.length m _ h) μ :=
  execute size site entry (WalkInput.of_outputs out chart endp pub rep full pos eq hn idx live)

end Reader

#print axioms chart_handoff
#print axioms WalkInput.of_outputs
#print axioms execute_from_outputs

end CVPRelease.RelocForest
