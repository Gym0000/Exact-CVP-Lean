import ExactCVP.ReleasePositions

/-!
# Scheduling the real retained positions, using their actual count words

The remaining law is evaluated from the two arrays and the stored
repetition count. No unfiltered list of plausible scales, externally
supplied rank branch, or oracle for the two movement prefixes is needed.
-/
namespace CVPRelease.Positions
open CVP.Parameters (Schedule Cost HasRate hot cold)
open LinftySVP.Algorithm (Memory Program State)
open FlagImage (Local)
open Spec (Basis Coeff)
open Greedy (Tapes replay)
open GridArgs (hotCount hotRows coldRows)
open CountGate (output)

variable {m n : ℕ} {A : Basis m n} {x : Tapes n} {t : Fin m → ℚ}
    {s z : State} {c : Schedule} {us : List (Coeff n)}

theorem Ready.samples (h : Ready c A t x us z) :
    GridArgs.Samples (replay A x n).basis c us z.mem ∧
      GridArgs.Counters c n (GridArgs.height (replay A x n).basis) z.mem := by
  obtain ⟨v,b,ready,old,pass⟩ := h.previous
  obtain ⟨a,f,r,u,input,step,phys⟩ := ready.previous
  let o := output A x a
  have high : 258 ≤ o := (show 258 ≤ a.free from ProjectRows.free_high input.layout).trans input.old
  have low : f ≤ b := by
    have p := (phys.frame 212 (by decide)).trans step.pointer
    rw [old,Int.natCast_inj] at p
    rw [p,RawCache.dest,RawCache.base]
    omega
  have eh : o + us.length*n ≤ f := input.room
  have keep : FlagBank.Before f r.mem z.mem := fun i hi lt =>
    (pass.stable _ (.inr (.inr (.inl ⟨by omega,lt.trans_le low⟩)))).trans
      ((phys.unchanged _ (by omega)).trans (step.old _ hi lt))
  have rows := FlagBank.table input.moves high eh keep
  have carry (i : ℕ) (bound : i = 105 ∨ 220 ≤ i ∧ i ≤ 255) : z.mem i = v.mem i :=
    pass.stable i (bound.imp_right Or.inl)
  have args := phys.result.input
  have total : z.mem 105 = (hotCount (replay A x n).basis c:ℤ) :=
    (carry 105 (by decide)).trans args.total
  have reg : GridArgs.Input c n (GridArgs.height (replay A x n).basis) o z.mem :=
    ⟨(carry _ (by decide)).trans args.rank,(carry _ (by decide)).trans args.divisor,
     (carry _ (by decide)).trans args.level,total,(carry _ (by decide)).trans args.base⟩
  have actual : z.mem 105 = (us.length:ℤ) :=
    (carry 105 (by decide)).trans ((phys.frame _ (by decide)).trans
      ((step.saved 105 (by unfold MoveBank.tracked;decide)).trans input.moveCount))
  have k : us.length = hotCount (replay A x n).basis c := Int.natCast_inj.mp (actual.symm.trans total)
  have raw : GridArgs.Result c n (GridArgs.height (replay A x n).basis) o z.mem := ⟨reg,pass.counters⟩
  exact ⟨raw.samples (RunArgs.read_eq k rows),pass.counters⟩

noncomputable def actual (A : Basis m n) (t : Fin m → ℚ) (v : Memory) (search : Warm.Search n PMF) :=
  FirstFold.pairPruned (GridArgs.directCall A t RecPlan.fair v)
    (fun p => GridArgs.hotTrial A t RecPlan.fair v search (GridArgs.margin v p))
    (firstList v) (secondList v) (v 125).toNat 0

theorem Ready.turns (h : Ready c A t x us z) (search : Warm.Search n PMF) :
    actual (replay A x n).basis t z.mem search = GridOrder.turns (replay A x n).basis t c us search := by
  obtain ⟨sampled,counters⟩ := h.samples
  have eq := sampled.turns_eq t search counters
  rw [GridArgs.turns,GridArgs.coldScales,GridArgs.hotScales,counters.lower,counters.upper,
    Int.toNat_natCast,Int.toNat_natCast] at eq
  rw [actual,h.low,h.high]
  exact eq

noncomputable def walk (A : Basis m n) (t : Fin m → ℚ) (v : Memory)
    (c : Schedule) (Z : Program) (T : ℕ → ℕ) :=
  (FirstFold.seqP (actual A t v (GridSolve.search A t c Z T))).map (CleanList.choose A t)

theorem Ready.law (h : Ready c A t x us z) (Z : Program) (T : ℕ → ℕ) :
    walk (replay A x n).basis t z.mem c Z T =
    StreamGate.walk (replay A x n).basis t c Z T us := by
  rw [walk,h.turns];rfl

#print axioms Ready.samples
#print axioms Ready.turns
#print axioms Ready.law
end CVPRelease.Positions
