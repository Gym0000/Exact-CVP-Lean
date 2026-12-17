import ExactCVP.ReleaseRoundArenaStart

/-! # The new frontier preserves the actual ordered action law -/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule cold hot)
open Spec (Basis Coeff)
open Greedy (Tapes replay)
open LinftySVP.Algorithm (Program State Memory)
open TrialTable (Rows actions)
open RoundImage (Core)

variable {m n X Y a b d e w L N : ℕ} {c : Schedule} {p : Plan} {r : Core m n}
    {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {u v : Memory} {s z y : State} {P Z : Program} {T : ℕ → ℕ}
    {rs : List TurnTable.Request} {xs ys : List Grid.Width}

/-- The movement bank and the exact lengths and parameters used by each
of the two builders survive both pieces of the prologue. -/
theorem rows_after (ready : TrialTable.Ready c A t x us z)
    (cache : CacheRun P z s a b (replay A x n).basis t) (hd : Header P w s y) :
    Rows (replay A x n).basis c us (z.mem 131).toNat y.mem := by
  obtain ⟨o,lo,hi,len,args,data⟩ := ready.rows
  have out := cache.execution.result
  have keep (i : ℕ) (k : i = 105 ∨ 120 ≤ i ∧ i ≤ 127 ∨ i = 224 ∨ i = 231 ∨
      i = 240 ∨ i = 251) : y.mem i = z.mem i :=
    (hd.same _ (by omega) (by omega)).trans (out.low _ (by unfold ColdCache.held; omega))
  have last := (GridSwitch.nextBound _ _ _).1.trans (original ready).last
  have inp := args.input
  have ctr := args.counters
  refine ⟨o,lo,hi,len,⟨?_,?_⟩,FlagBank.table data lo (hi.trans last)
    (fun i l h => (hd.same i (by omega) (by omega)).trans (out.high i (by omega) h))⟩
  · exact ⟨(keep _ (by decide)).trans inp.rank,(keep _ (by decide)).trans inp.divisor,
      (keep _ (by decide)).trans inp.level,(keep _ (by decide)).trans inp.total,
      (keep _ (by decide)).trans inp.base⟩
  · exact ⟨(keep _ (by decide)).trans ctr.upper,(keep _ (by decide)).trans ctr.lower,
      (keep _ (by decide)).trans ctr.tags,(keep _ (by decide)).trans ctr.hotTable,
      (keep _ (by decide)).trans ctr.coldTable,(keep _ (by decide)).trans ctr.trials,
      (keep _ (by decide)).trans ctr.forest,(keep _ (by decide)).trans ctr.shorter⟩

theorem actions_at (bank : Rows B c us X u) (t : Fin m → ℚ)
    (search : CVPRelease.Warm.Search n PMF) :
    actions B t u search = TurnTable.actions u (GridOrder.directLaw B t c us)
      (GridOrder.trialLaw B t c us search) 0 := by
  have samp := bank.samples
  have ctr := bank.registers.1.counters
  have direct : GridArgs.directCall B t RecPlan.fair u = GridOrder.directLaw B t c us :=
    funext (samp.direct_eq t RecPlan.fair ctr)
  have paired : (fun q => GridArgs.hotTrial B t RecPlan.fair u search (GridArgs.margin u q)) =
      GridOrder.trialLaw B t c us search := by
    funext q k
    rw [ctr.margin]
    exact samp.trial_eq t RecPlan.fair ctr search q k
  rw [actions,direct,paired]

theorem same_actions (left : NextTurn.Table v X xs Y ys N d rs)
    (right : NextTurn.Table u X xs Y ys N e rs) {α : Type}
    (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (zero : α) :
    TurnTable.actions v D H zero = TurnTable.actions u D H zero := by
  rw [TurnTable.actions,TurnTable.actions,TurnTable.decode,TurnTable.decode,left.read_eq,right.read_eq]
  apply List.map_congr_left
  intro q mem
  cases left.valid q mem with
  | pick => rfl
  | direct i hi =>
    simp [TurnTable.interpret,TurnTable.direct,(left.cold i hi).pair_eq,(right.cold i hi).pair_eq]
  | hot i j hi hj _ =>
    simp [TurnTable.interpret,TurnTable.trial,(left.cold i hi).pair_eq,(right.cold i hi).pair_eq,
      (left.hot j hj).pair_eq,(right.hot j hj).pair_eq]

theorem model_law (p : Plan) (ready : TrialTable.Ready c A t x us z)
    (cache : CacheRun P z s a b (replay A x n).basis t) (hd : Header P d s y)
    (Z : Program) (T : ℕ → ℕ) (w : ℕ) :
    RoundImage.law (model p c A t x z Z T w y.mem) =
      TrialTable.walk (replay A x n).basis t z.mem c Z T := by
  let B := (replay A x n).basis
  let search := GridSolve.search B t c Z T
  have old := ready.image.arrays
  have left := old.high
  have mid := (TrialTable.layout (replay A x n).basis c (z.mem 131).toNat).1
  have input := NextTurn.of_result ready.image.out old.frontier
    (NextTurn.rows_of_pack old.coldWords (fun _ => by omega) (NextTurn.accepted_positive B (cold c n)))
    (NextTurn.rows_of_pack old.hotWords (fun _ => by omega) (NextTurn.accepted_positive B (hot c n)))
  have now := hd.table (table_after ready.image cache.execution.result)
  rw [ready.image.out.read_eq] at now
  have eq : actions B t y.mem search = actions B t z.mem search := by
    rw [actions_at (rows_after ready cache hd),actions_at ready.rows]
    exact same_actions now input _ _ _
  change (FirstFold.seqP (actions B t y.mem search)).map (CleanList.choose B t) = _
  rw [eq]
  rfl

#print axioms rows_after
#print axioms actions_at
#print axioms same_actions
#print axioms model_law

end CVPRelease.RoundArena
