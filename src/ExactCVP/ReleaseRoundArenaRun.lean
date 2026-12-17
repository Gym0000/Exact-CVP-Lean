import ExactCVP.ReleaseRoundArenaLaw

/-!
# Supplying the allocation plan to the physical fold

The body proofs and their two PC-dependent prices remain parameters.
They receive their grants before providing any execution. All descriptor
and suffix bounds hold at every Begin, with arbitrary previous answers.
-/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open RoundImage (Core Branches Begin Calls Back)
open FlagImage (Stage)
open TurnTable (Request)

variable {m n L D H w a b d F inc pc : ℕ} {p : Plan} {c : Schedule} {r : Core m n}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {z s y : State} {P Z : Program} {T : ℕ → ℕ} {branches : Branches}
    {rs : List Request} {old : Option (Coeff n)} {row : Coeff n}

/-- This interface is available before constructing RoundImage.Calls.
In the paired branch the permanent wire is recovered from this Begin. -/
structure Grants (p : Plan) (L : ℕ) (r : Core m n) : Prop where
  allocation : Allocated p L r
  direct : ∀ rs d F old s, Begin r rs d F r.growth.direct old s → Cold p L r rs F
  paired : ∀ rs d F old s, Begin r rs d F r.growth.trial old s →
    Warm p L r rs F ∧ ∃ k, WireAt k F r.B r.t s.mem
  fallback : ∀ pc rs d F old s,
    RoundImage.Loop r pc (TurnTable.fallback :: rs) old s d F →
      Interval p L r rs F r.growth.fallback F (F+n)

theorem Started.grants (h : Started p L r z y) : Grants p L r := by
  obtain ⟨k,wire⟩ := h.wire
  exact ⟨h.toAllocated,fun _ _ _ _ _ e => h.toAllocated.direct e,
    fun _ _ _ _ _ e => ⟨h.toAllocated.paired e,k,wire.begin e⟩,
    fun _ _ _ _ _ _ e => h.toAllocated.fallback e⟩

/-- On return use 225, even if 212 was used as arbitrary scratch by the
body. The result pointer may point into an earlier read-only array. -/
theorem Grants.back (h : Grants p L r) (e : Begin r rs d F inc old s)
    (out : Back r pc F inc s row y) :
    Inside p L r rs F inc (y.mem 225).toNat ∧
    LinftySVP.Algorithm.bits (y.mem 225) ≤ p.width r.c n L ∧
    LinftySVP.Algorithm.bits (y.mem 217) ≤ p.width r.c n L := by
  obtain ⟨i,G,ptr,free,lo,hi,_,resident⟩ := out.data
  have atEnd := (h.allocation.visit e).point lo hi
  have rowEnd : i+n ≤ G := resident.finish
  rw [free,ptr,Int.toNat_natCast,Setup.bits_nat,Setup.bits_nat]
  exact ⟨atEnd,atEnd.bits,atEnd.address (Nat.le_of_add_right_le rowEnd)⟩

/-- Use the real fold implementation with a readback equation. The old
TurnTable.Result.next field would describe the frontier *before* the cache. -/
theorem round (start : RoundImage.Start r pc s)
    (read : TurnTable.read r.source = r.script)
    (site : Guest.Placed P pc (RoundImage.program branches pc))
    (calls : Calls P r branches pc D H) :
    ∃ μ, Stage P s (RoundImage.costAll r branches pc D H)
      (RoundImage.law r) (RoundImage.End r branches pc) μ := by
  have loc := RoundImage.sites site
  obtain ⟨u,move,entry⟩ := RoundImage.boot start loc
  rw [← read] at entry
  let fees := RoundImage.fees r branches pc D H
  let plan := TrialFold.plan P r.B r.t r.source r.source r.search fees (RoundImage.Ready r pc)
    (RoundImage.End r branches pc)
  have impl : plan.Implementation := RoundImage.implementation start.base loc calls
  obtain ⟨μ,stage⟩ := plan.execute impl (TurnTable.read r.source) none u entry
  have price : plan.price (TurnTable.read r.source) =
      TrialFold.bill fees r.refs.xs.length r.refs.ys.length r.refs.N := by
    rw [read]
    exact TrialFold.prices fees r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N
  rw [price] at stage
  unfold plan at stage
  rw [TrialFold.reference] at stage
  exact stage.before move

theorem reached_mono {i j : ℕ} {U : Tiny.Change n}
    (out : SearchFork.reached pc L i U row y) (le : i ≤ j) :
    SearchFork.reached pc L j U row y := by
  obtain ⟨u,src,dst,hu,hs,change,last,small,ports⟩ := out.2.place
  exact ⟨out.1,out.2.live,out.2.well,u,src,dst,hu,hs,change,last,small.trans le,ports⟩

theorem Started.handoff (h : Started p L r z y)
    (site : Guest.Placed P y.pc (RoundImage.program branches y.pc))
    (clients : Grants p L r → Calls P r branches y.pc D H) :
    ∃ μ, Stage P y (RoundImage.costAll r branches y.pc D H) (RoundImage.law r)
      (SearchFork.reached (y.pc+(RoundImage.program branches y.pc).length)
        r.inputLength (p.width r.c n L) r.change) μ := by
  obtain ⟨μ,stage⟩ := round h.start h.readback site (clients h.grants)
  rw [← RoundImage.done_eq]
  exact ⟨μ,stage.segment,stage.law,fun e he =>
    ⟨reached_mono (stage.post e he).1 h.bits,(stage.post e he).2⟩⟩

/-- Real prologue charges are added after choosing the allocation.
This theorem only uses the supplied body prices at this placement. -/
theorem execute (p : Plan) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready c A t x us z)
    (site : Guest.Placed P z.pc (program branches z.pc)) (Z : Program) (T : ℕ → ℕ) (w : ℕ) :
    let L := (cvpBits A t).length
    let B := (replay A x n).basis
    let f := (z.mem 212).toNat
    let cost := ColdCache.cost m n (ColdCache.width B t z.mem) f.size z.pc.size +
      (ScheduleRAM.budget 5 (p.headerWidth c n L)).time
    ∃ s y a b, CacheRun P z s a b B t ∧ Header P (p.headerWidth c n L) s y ∧
      let r := model p c A t x z Z T w y.mem
      Started p L r z y ∧ Grants p L r ∧ y.pc = z.pc+244 ∧
      Guest.Placed P y.pc (RoundImage.program branches y.pc) ∧
      ∀ D H, (Grants p L r → Calls P r branches y.pc D H) →
        ∃ μ, Stage P z (cost + RoundImage.costAll r branches y.pc D H)
          (TrialTable.walk B t z.mem c Z T)
          (SearchFork.reached (z.pc+(program branches z.pc).length) L
            (p.width c n L) (replay A x n).change) μ := by
  intro L B f cost
  obtain ⟨s,y,a,b,cache,hd,h,loc,whereAt⟩ := prepare p full ready site Z T w
  refine ⟨s,y,a,b,cache,hd,h,h.grants,loc,whereAt,?_⟩
  intro D H calls
  obtain ⟨μ,stage⟩ := h.handoff whereAt calls
  have done : y.pc + (RoundImage.program branches y.pc).length =
      z.pc + (program branches z.pc).length := by
    rw [loc,length,Nat.add_assoc]
  rw [done,model_law p ready cache hd Z T w] at stage
  exact stage.before ((cache.execution.local_run le_rfl).join hd.paid)

#print axioms RoundImage.program
#print axioms Grants.back
#print axioms round
#print axioms Started.handoff
#print axioms execute

end CVPRelease.RoundArena
