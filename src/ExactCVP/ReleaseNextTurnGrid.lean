import ExactCVP.ReleaseNextTurnLink

/-! # Handoff to the actual chronological grid arguments -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open TurnTable (requests encode pair read readAt interpret count fallback trial)
open GridRAM (pack)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff)
open TurnTable (accepted)

variable {m v : Memory} {X Y N f d F n L k b H : ℕ} {xs ys : List Grid.Width}
  {rs skip rest : List Request} {P : Program} {s t : State} {e : Exits} {a : Action}

theorem Kept.counters {c : Schedule} (h : Kept a m v) (ctr : GridArgs.Counters c n H m) :
    GridArgs.Counters c n H v := by
  exact ⟨(h.low _ (by decide) (by decide)).trans ctr.upper,
    (h.low _ (by decide) (by decide)).trans ctr.lower,
    (h.low _ (by decide) (by decide)).trans ctr.tags,
    (h.low _ (by decide) (by decide)).trans ctr.hotTable,
    (h.low _ (by decide) (by decide)).trans ctr.coldTable,
    (h.low _ (by decide) (by decide)).trans ctr.trials,
    (h.low _ (by decide) (by decide)).trans ctr.forest,
    (h.low _ (by decide) (by decide)).trans ctr.shorter⟩

theorem Result.tolerance {c : Schedule} {x y : ℕ} {u q : Grid.Width}
    (h : Result P e s t d k (.hot x y u q L)) (ctr : GridArgs.Counters c n H s.mem) :
    GridArgs.Counters c n H t.mem ∧
    GridArgs.ratioAt t.mem 154 = ActualTags.tolerance c n (GridSolve.decode u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,margin,_⟩ := h.out
  refine ⟨h.preserved.counters ctr,?_⟩
  rw [margin,GridArgs.margin,RationalChart.Exact.mul_eq,RationalChart.Exact.integer_eq,
    ctr.tags,Int.cast_natCast,ActualTags.tolerance_eq]

variable (A : Basis b n) (z : Fin b → ℚ) (search : Warm.Search n PMF)

/-- A specification of the next call using the physical argument registers.
The algorithms named here are only mathematical continuations. -/
noncomputable def handoff (m v : ℕ → ℤ) : Action → Option (PMF (Coeff n))
  | .done => none
  | .pick .. => some (PMF.pure 0)
  | .direct .. => some (GridArgs.directCall A z RecPlan.fair m (GridArgs.ratioAt v 152))
  | .hot .. => some (GridArgs.hotTrial A z RecPlan.fair m search
      (GridArgs.ratioAt v 154) (GridArgs.ratioAt v 152))

theorem Result.handoff_eq (h : Result P e s t d k a) (tags : s.mem 122 = m 122) :
    handoff A z search m t.mem a =
      a.view (GridArgs.directCall A z RecPlan.fair m ∘ GridSolve.decode)
        (fun p q => GridArgs.hotTrial A z RecPlan.fair m search
          (GridArgs.margin m (GridSolve.decode p)) (GridSolve.decode q)) (PMF.pure 0) := by
  cases a with
  | done | pick => rfl
  | direct =>
    obtain ⟨_,_,_,_,width,_⟩ := h.out
    rw [handoff,width]
    rfl
  | hot =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,width,_,margin,_⟩ := h.out
    simp only [handoff,width,margin,Action.view,GridArgs.margin,tags]

/-- At any split of the real accepted tables, the physical pair and
tolerance select the item at precisely that list index. The movement
rows are interpreted in the original grid memory m. -/
theorem grid_handoff
    (out : TurnTable.Result X (accepted A (m 121).toNat).length Y
      (accepted A (m 120).toNat).length (m 125).toNat f m)
    (hf : 258 ≤ f)
    (cold : WordsAt m X (pack (accepted A (m 121).toNat)))
    (hot : WordsAt m Y (pack (accepted A (m 120).toNat)))
    (hx : accepted A (m 121).toNat ≠ [] → 257 ≤ X)
    (hy : accepted A (m 120).toNat ≠ [] → 257 ≤ Y)
    (ports : Ports m F n L)
    (eq : requests X (accepted A (m 121).toNat).length Y
      (accepted A (m 120).toNat).length (m 125).toNat = skip ++ rest)
    (mem : s.mem = atSuffix m f skip rest)
    (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    let a := current s.mem rest
    ∃ t, Result P e s t (f+3*skip.length) rest.length a ∧
      handoff A z search m t.mem a = (GridArgs.turns A z m search)[skip.length]? := by
  let D := GridArgs.directCall A z RecPlan.fair m
  let G := fun x => GridArgs.hotTrial A z RecPlan.fair m search (GridArgs.margin m x)
  have left := rows_of_pack cold hx (accepted_positive A _)
  have right := rows_of_pack hot hy (accepted_positive A _)
  have tab := (of_result out hf left right).atSuffix eq
  have hp := ports.atSuffix f skip rest
  rw [← mem] at tab hp
  obtain ⟨t,path,_⟩ := tab.dispatch hp live here
  have order := (order_suffix (D ∘ GridSolve.decode)
    (fun x y => G (GridSolve.decode x) (GridSolve.decode y)) (PMF.pure 0)
    out hf left right eq).2
  have whole := out.decode_eq cold hot (D ∘ GridSolve.decode)
    (fun x y => G (GridSolve.decode x) (GridSolve.decode y)) (PMF.pure 0)
  have law := out.grid_args A z search m cold hot
  change TurnTable.decode m (D ∘ GridSolve.decode)
    (fun x y => G (GridSolve.decode x) (GridSolve.decode y)) (PMF.pure 0) = _ at law
  rw [← mem] at order
  refine ⟨t,path,?_⟩
  have tags : s.mem 122 = m 122 := by simp [mem,atSuffix,Finsupp.update_apply]
  rw [path.handoff_eq A z search tags,← law,whole]
  exact order

#print axioms Kept.counters
#print axioms Result.tolerance
#print axioms Result.handoff_eq
#print axioms grid_handoff

end CVPRelease.NextTurn
