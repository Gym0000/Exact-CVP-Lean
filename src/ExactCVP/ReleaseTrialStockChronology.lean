import ExactCVP.ReleaseTrialStockPayload

/-! # The real table writer and the chronological consumer -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open LinftySVP.Algorithm (run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open TrialTable (duration charge price)
open TurnTable (read)
open NextTurn (peek Exits)
variable {P : Program} {e : Exits} {G : ℕ}

/-- The order law uses the physical arrays and counters after allocation.
No equality at the free pointer is needed. -/
theorem Stock.actions (h : Stock c A t x us F v) (search : Warm.Search n PMF) :
    TrialTable.actions (replay A x n).basis t v search =
      GridOrder.turns (replay A x n).basis t c us search := by
  let B := (replay A x n).basis
  have act {α : Type} (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (z : α) :
      TurnTable.actions v D H z = FirstFold.pairPruned D H
        ((coldPairs B c).map GridSolve.decode) ((hotPairs B c).map GridSolve.decode)
        (copies c n) z := by
    rw [TurnTable.actions,h.tables.ordered,NextTurn.ordered,FirstFold.pairPruned]
    simp only [List.map_map,List.flatMap_map,FirstFold.blockActs,B]
  have ctr := h.moves.counters
  rw [← h.moves.samples.turns_eq t search ctr,GridArgs.turns,GridArgs.coldScales,
    GridArgs.hotScales,ctr.lower,ctr.upper,ctr.trials,Int.toNat_natCast,Int.toNat_natCast,
    Int.toNat_natCast,TrialTable.actions,act]
  rw [show (coldPairs B c).map GridSolve.decode = GridSolve.positions B (cold c n) from
    TurnTable.accepted_eq .., show (hotPairs B c).map GridSolve.decode =
    GridSolve.positions B (hot c n) from TurnTable.accepted_eq ..]
  rfl

theorem Stock.law (h : Stock c A t x us F u) (fr : Frame F u v)
    (Z : Program) (T : ℕ → ℕ) :
    TrialTable.walk (replay A x n).basis t v c Z T =
      TrialTable.walk (replay A x n).basis t u c Z T := by
  rw [TrialTable.walk,TrialTable.walk,(h.keep fr).actions,h.actions]

/-- At arbitrary placement the existing materializer establishes the
stock on the same deterministic run, with its exact write frame. -/
theorem placed (initial : Positions.Ready c A t x us s) (main : Regime.main c n = true)
    (full : LinearIndependent ℚ A.col) (here : Guest.Placed P s.pc (TrialTable.program s.pc)) :
    let B := (replay A x n).basis
    let X := atReg s.mem 131
    let d := next B c X
    let K := duration B c
    let E := TurnTable.writes d (total B c)
    let W := TurnTable.window X (coldPairs B c).length (upperBase B c X)
      (hotPairs B c).length (copies c n) d
    ∃ z, TrialTable.Execution B c us X P s z ∧ Entry c A t x us z ∧
      Runs W TrialTable.text s.mem K E
        (fun v => v = z.mem ∧ Stock c A t x us (atReg v 212) v) ∧
      PrefixIn TrialTable.text s.mem K E ∧ SameOutside E s.mem z.mem ∧ WritePrefix P s K E ∧
      run P K s = PMF.pure z ∧ z.pc = s.pc+57 ∧ z.halted = false ∧
      z.time ≤ s.time + charge B c X s.pc ∧
      FlagImage.Local P s z (price c s.pc n (cvpBits A t).length) ∧
      (∀ j ≤ K, ∀ b ∈ (run P j s).support, SameOutside E s.mem b.mem) ∧
      (∀ fuel, run P (K+fuel) s = run P fuel z) ∧
      ∀ Z T, TrialTable.walk B t z.mem c Z T = Positions.walk B t s.mem c Z T := by
  obtain ⟨z,paid,pc,out,path,law⟩ := TrialTable.execute full initial here
  have post := entry out main full
  obtain ⟨_,_,pre,frame,writes,runEq,_,live,time,resume⟩ := path.certificate
  exact ⟨z,path,post,path.placed.path.runs ⟨rfl,post.stock⟩,pre,frame,writes,
    runEq,pc,live,time,paid,fun _ le _ hb => (path.prefix_at le hb).2.1,resume,law⟩

/-- Dispatch on the actual first descriptor, allowing the caller to
have advanced 212 since the entry. All exits and the site are arbitrary. -/
theorem dispatch (h : Stock c A t x us F s.mem) (ge : F ≤ G)
    (ptr : s.mem 212 = (G:ℤ)) (clean : Guest.Clean G s.mem) (live : s.halted = false)
    (here : At P s.pc (NextTurn.code s.pc e)) :
    let B := (replay A x n).basis
    let a := peek s.mem
    let d := atReg s.mem 150
    let k := atReg s.mem 151
    let cost := a.fee s.pc e d k
    ∃ z, NextTurn.Result P e s z d k a ∧ FlagImage.Local P s z cost ∧
      run P a.ticks s = PMF.pure z ∧ SameOutside a.writes s.mem z.mem ∧
      WritePrefix P s a.ticks a.writes ∧ z.time ≤ s.time + cost ∧
      NextTurn.Table z.mem (atReg s.mem 131) (coldPairs B c) (atReg s.mem 119)
        (hotPairs B c) (atReg s.mem 125) (d+a.advance) (read s.mem).tail ∧
      NextTurn.Ports z.mem (NextTurn.nextFront G a) n (labels c n) ∧
      ∀ search, NextTurn.handoff B t search s.mem z.mem a =
        (GridOrder.turns B t c us search).head? := by
  obtain ⟨tab,num,stop⟩ := h.tables.physical
  have ports := h.ports ge ptr clean
  obtain ⟨_,_,_,z,path,paid,law,_,_,time,_,_,_,fr,_,pre,_,_,_,_,_,_,_,tail,_,newPorts,
    _,_,decode,_⟩ := NextTurn.release tab ports (stop.le.trans ge) live here
  dsimp only
  rw [num]
  refine ⟨z,path,paid,law,fr,pre,time,tail,newPorts,?_⟩
  intro search
  rw [← h.actions search,path.handoff_eq _ _ _ rfl]
  exact (decode _ _ _).1

#print axioms Stock.actions
#print axioms Stock.law
#print axioms placed
#print axioms dispatch

end CVPRelease.TrialStock
