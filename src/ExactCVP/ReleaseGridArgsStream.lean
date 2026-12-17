import ExactCVP.ReleaseGridArgsPhysical

/-!
# Reuse of a completed movement stream

A caller may arrange the five low words after a movement return. Only
preservation of the high arrays is used across that interface. The joint
law below is a function of the one stream, including any duplicate rows.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

open CVP.Parameters (Cost)
open CVPRelease.Flow (Exit)
open IssuedClip.Flow (map_on)

variable {m n o p b : ℕ} {A : Basis m n} {c : Schedule}
  {P S : Program} {τ : Cost} {X : MatVec.Mat m n} {e : ℤ} {x : State}

/-- The label type from the actual movement run at the public height. -/
abbrev StreamExit (A : Basis m n) := Exit (List (MoveStream.Label m n (height A)))

variable {μ : PMF (StreamExit A)} {entry ret : StreamExit A → Memory}

/-- Every supported exit has the same deterministic preparation time.
No condition is placed on how the map is extended outside the support. -/
structure Returns (A : Basis m n) (c : Schedule) (o : ℕ) (μ : PMF (StreamExit A))
    (entry ret : StreamExit A → Memory) : Prop where
  path : ∀ z ∈ μ.support, ExactRun (account c n (height A)) text (entry z) (ret z)
    (ticks c n) writes
  post : ∀ z ∈ μ.support, Physical A c o (entry z) (ret z)
  kept : ∀ z ∈ μ.support, High z.state.mem (ret z)
  samples : ∀ z ∈ μ.support, Samples A c (MoveStream.read z.state.mem n o (hotCount A c)) (ret z)

theorem returns (ho : 256 < o) (hq : 0 < c.q)
    (ports : ∀ z ∈ μ.support, High z.state.mem (entry z) ∧ Input c n (height A) o (entry z)) :
    ∃ ret, Returns A c o μ entry ret := by
  classical
  have available (z : StreamExit A) : ∃ v, z ∈ μ.support →
      ExactRun (account c n (height A)) text (entry z) v (ticks c n) writes ∧
      Physical A c o (entry z) v := by
    by_cases hz : z ∈ μ.support
    · obtain ⟨v, h⟩ := physical_exact hq (ports z hz).2
      exact ⟨v, fun _ => h⟩
    · exact ⟨entry z, fun h => (hz h).elim⟩
  choose ret valid using available
  have kept (z) (hz : z ∈ μ.support) := (ports z hz).1.trans (valid z hz).2.unchanged
  exact ⟨ret, fun z hz => (valid z hz).1, fun z hz => (valid z hz).2, kept,
    fun z hz => (valid z hz).2.result.original (kept z hz) ho⟩

/-- Coupling is explicit. The hot marginal is the complete list and
the cold marginal is its deterministic prefix, with no second draw. -/
theorem Returns.joint (r : Returns A c o μ entry ret)
    (g : MoveStream.Run P S τ A X e p b o (height A) (Moves.gridExponent A)
      (hotCount A c) x μ) :
    let K := NetCall.service S τ
    μ.map (fun z => (hotRows n (ret z), coldRows n (ret z))) =
      (ForestInput.moving A RecPlan.fair K c 4).map (fun us =>
        (us, ForestInput.prefixOf A (cold c n) 4 us)) ∧
    μ.map (fun z => hotRows n (ret z)) = ForestInput.moving A RecPlan.fair K c 4 ∧
    μ.map (fun z => coldRows n (ret z)) =
      RobustNet.sample A K (Moves.gridExponent A) (cold c n) 4 := by
  intro K
  have all := g.moving (c := c) (confidence := 4) rfl rfl rfl
  have part := g.prefix (c := c) (confidence := 4) rfl rfl rfl
    ((nested c n).1.trans (nested c n).2.1)
  have both (z) (hz : z ∈ μ.support) :=
    (r.samples z hz).both (r.post z hz).result.counters
  refine ⟨?_, (map_on (fun z hz => (r.samples z hz).whole)).trans all,
    (map_on (fun z hz => (both z hz).2)).trans part⟩
  unfold K
  rw [← all, PMF.map_comp]
  exact map_on fun z hz => Prod.ext (r.samples z hz).whole (both z hz).2

/-- The exact law of the whole solver can use the register interpretation
after a single physical stream. The right side requests no more movements. -/
theorem Returns.program (r : Returns A c o μ entry ret)
    (g : MoveStream.Run P S τ A X e p b o (height A) (Moves.gridExponent A)
      (hotCount A c) x μ) (t : Fin m → ℚ) (draw : DenseCoeff.Interpreter n PMF) :
    let search := fun w l u => Orient.program c A t w l u RecPlan.fair draw
    GridSolve.program A t RecPlan.fair c (NetCall.service S τ) draw =
      μ.bind (fun z => (FirstFold.seqP (turns A t (ret z) search)).map (CleanList.choose A t)) := by
  intro search
  have all := g.moving (c := c) (confidence := 4) rfl rfl rfl
  change (ForestInput.moving A RecPlan.fair (NetCall.service S τ) c 4).bind
    (fun us => GridSolve.walk A t RecPlan.fair c us search) = _
  rw [← all, PMF.bind_map]
  exact Flow.bind_on fun z hz => (r.samples z hz).order t search (r.post z hz).result.counters

/-- One supported execution retains the observed rows and all the tapes. -/
theorem Returns.stored (r : Returns A c o μ entry ret)
    (g : MoveStream.Run P S τ A X e p b o (height A) (Moves.gridExponent A)
      (hotCount A c) x μ) {z : StreamExit A} (hz : z ∈ μ.support) :
    hotRows n (ret z) = z.value.map MoveStream.row ∧
    coldRows n (ret z) = (z.value.map MoveStream.row).take (ret z 127).toNat ∧
    MoveStream.tapes A (height A) (ret z) p (hotCount A c) = z.value.map Prod.fst := by
  have saved := g.stored hz
  have samp := r.samples z hz
  have highP : 256 < p := by
    have := g.entry.room.high
    have := g.entry.room.outputEnd
    omega
  exact ⟨samp.whole.trans saved.rows, by rw [← saved.rows, samp.take],
    ((r.kept z hz).tapes highP A _ _).trans saved.bits⟩

theorem stream (g : MoveStream.Run P S τ A X e p b o (height A) (Moves.gridExponent A)
      (hotCount A c) x μ) (hq : 0 < c.q)
    (ports : ∀ z ∈ μ.support, High z.state.mem (entry z) ∧ Input c n (height A) o (entry z)) :
    ∃ ret, Returns A c o μ entry ret ∧
      μ.map (fun z => (hotRows n (ret z), coldRows n (ret z))) =
        (ForestInput.moving A RecPlan.fair (NetCall.service S τ) c 4).map
          (fun us => (us, ForestInput.prefixOf A (cold c n) 4 us)) := by
  have ho := g.entry.room.high
  obtain ⟨ret, r⟩ := returns (by omega : 256 < o) hq ports
  exact ⟨ret, r, (r.joint g).1⟩

#print axioms returns
#print axioms Returns.joint
#print axioms Returns.program
#print axioms Returns.stored
#print axioms stream

end CVPRelease.GridArgs
