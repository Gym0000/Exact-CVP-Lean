import ExactCVP.ReleaseNextTurnBoundary

/-! # A concrete producer with repeated cold rows and two copies per trial -/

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

namespace Boundary

/-- Two identical cold rows, one rationally equal hot row, scratch junk
and a caller sentinel. -/
noncomputable def fixture (L : ℕ) : Memory :=
  let m := ((((((0 : Memory).update 258 2).update 259 4).update 260 2).update 261 4
    ).update 262 3).update 263 6
  let h := (((((m.update 131 258).update 132 2).update 119 262).update 115 1).update 125 2)
  (((((h.update 122 L).update 240 3).update 212 264).update 257 (-17)).update 154 (-99))

theorem update_clean {m : Memory} {i : ℕ} {a : ℤ} (lo : i < 264)
    (clean : Guest.Clean 264 m) : Guest.Clean 264 (m.update i a) := by
  intro j hj
  simp [Finsupp.update_apply,show j ≠ i by omega,clean _ hj]

theorem fixture_data (L : ℕ) :
    TurnTable.Inputs 258 2 262 1 2 (fixture L) ∧ Ports (fixture L) 264 3 L ∧
    Rows (fixture L) 258 [(2,4),(2,4)] ∧ Rows (fixture L) 262 [(3,6)] ∧
    fixture L 257 = -17 := by
  refine ⟨?_,⟨?_,?_,?_,by decide,?_⟩,?_,?_,?_⟩
  · constructor <;> simp [fixture,Finsupp.update_apply]
  · simp [fixture,Finsupp.update_apply]
  · simp [fixture,Finsupp.update_apply]
  · simp [fixture,Finsupp.update_apply]
  · unfold fixture
    repeat' refine update_clean (by decide) ?_
    intro j _
    simp
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i <;> constructor <;> simp [fixture,Finsupp.update_apply,PairAt,Positive]
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    constructor <;> simp [fixture,Finsupp.update_apply,PairAt,Positive]
  · simp [fixture,Finsupp.update_apply]

def prior : List Request :=
  [TurnTable.direct 258 0, TurnTable.direct 258 1, fallback, trial 258 262 0 0,
    trial 258 262 0 0, trial 258 262 1 0]

def last : List Request := [trial 258 262 1 0]

theorem fixture_table (L : ℕ) :
    ∃ m, Edge.ExactRun (TurnTable.window 258 2 262 1 2 264) TurnTable.text (fixture L) m
      134 (TurnTable.writes 264 7) ∧ TurnTable.Result 258 2 262 1 2 264 m ∧
      Table m 258 [(2,4),(2,4)] 262 [(3,6)] 2 264 (prior ++ last) ∧
      Ports m 285 3 L ∧ m 257 = -17 := by
  obtain ⟨args,p,cold,hot,old⟩ := fixture_data L
  obtain ⟨m,path,out⟩ := TurnTable.exact_run p.high args p.free
  obtain ⟨tab,ports⟩ := materialized (m:=fixture L) (v:=m) (xs:=[(2,4),(2,4)]) (ys:=[(3,6)])
    out path.frame cold hot p
  exact ⟨m,path,out,tab,ports,(path.frame _ (by rw [TurnTable.mem_writes]; omega)).trans old⟩

def ends : Exits := ⟨90,91,92,93⟩
def host : Program := List.replicate 37 .halt ++ code 37 ends ++ List.replicate 60 .halt

theorem site : At host 37 (code 37 ends) := by
  have h := embedded (List.replicate 37 .halt) (List.replicate 60 .halt) ends
  rw [List.length_replicate] at h
  exact h

/-- The second copy of the last pair is reached at 282. The exit header
points just beyond the table, with no reset of the caller sentinel. -/
theorem relocated_last (L : ℕ) :
    ∃ m, TurnTable.Result 258 2 262 1 2 264 m ∧
      let v := atSuffix m 264 prior last
      let s : State := ⟨37,v,false,8,2⟩
      ∃ t, run host 21 s = PMF.pure t ∧ t.pc = 92 ∧ t.mem 150 = 285 ∧ t.mem 151 = 0 ∧
        t.mem 152 = 3 ∧ t.mem 153 = 6 ∧ t.mem 154 = (L:ℤ)*2 ∧ t.mem 155 = 4 ∧
        t.mem 156 = 2 ∧ t.mem 157 = 4 ∧ t.mem 212 = 285 ∧ t.mem 257 = -17 ∧
        Local host s t ((Action.hot 260 262 (2,4) (3,6) L).fee 37 ends 282 1) ∧
        Chunks.Follows host s ((Action.hot 260 262 (2,4) (3,6) L).trace 282) := by
  obtain ⟨m,_,out,tab,p,old⟩ := fixture_table L
  let v := atSuffix m 264 prior last
  let s : State := ⟨37,v,false,8,2⟩
  have suf : Table s.mem 258 [(2,4),(2,4)] 262 [(3,6)] 2 282 [⟨2,260,262⟩] :=
    tab.atSuffix (skip:=prior) (rest:=last) rfl
  have ports : Ports s.mem 285 3 L := p.atSuffix 264 prior last
  obtain ⟨t,path⟩ := hot (P:=host) (s:=s) (e:=ends) suf.head
    (suf.cold 1 (by decide)) (suf.hot 0 (by decide)) ports.tags rfl site
  obtain ⟨front,_,_,q,u,tol,_⟩ := path.out
  refine ⟨m,out,t,path.law,path.path.pc,path.cursor,path.remaining,q.1,q.2,?_,tol.2,u.1,u.2,
    front.trans ports.free,path.preserved.caller.trans ?_,path.localRun,path.path.follows⟩
  · rw [tol.1,Nat.cast_mul]
    rfl
  · change v 257 = -17
    simp [v,atSuffix,Finsupp.update_apply,old]

/-- At the interior fallback the four hot entries remain. The three
clean cells become the chosen row without modifying any high word. -/
theorem interior_pick :
    ∃ m, TurnTable.Result 258 2 262 1 2 264 m ∧
      let v := atSuffix m 264 (prior.take 2) ((prior.drop 2) ++ last)
      let s : State := ⟨37,v,false,0,0⟩
      ∃ t, run host 15 s = PMF.pure t ∧ t.pc = 93 ∧ t.mem 150 = 273 ∧ t.mem 151 = 4 ∧
        t.mem 217 = 285 ∧ t.mem 225 = 288 ∧ t.mem 212 = 288 ∧
        WordsAt t.mem 285 [0,0,0] ∧ Guest.Clean 288 t.mem ∧
        read t.mem = [trial 258 262 0 0,trial 258 262 0 0,trial 258 262 1 0,trial 258 262 1 0] := by
  obtain ⟨m,_,out,tab,p,_⟩ := fixture_table 0
  let v := atSuffix m 264 (prior.take 2) ((prior.drop 2) ++ last)
  let s : State := ⟨37,v,false,0,0⟩
  have suf : Table s.mem 258 [(2,4),(2,4)] 262 [(3,6)] 2 270 ((prior.drop 2) ++ last) :=
    tab.atSuffix (skip:=prior.take 2) (rest:=(prior.drop 2) ++ last) rfl
  have ports : Ports s.mem 285 3 0 := p.atSuffix 264 (prior.take 2) ((prior.drop 2) ++ last)
  obtain ⟨t,path,_,_,_,reads,_⟩ := suf.dispatch (P:=host) (s:=s) (e:=ends) ports rfl site
  have eq : current s.mem (prior.drop 2 ++ last) = .pick 285 3 := by
    change Action.pick (s.mem 212).toNat (s.mem 240).toNat = _
    rw [ports.free,ports.rank,Int.toNat_natCast,Int.toNat_natCast]
  rw [eq] at path
  obtain ⟨src,dst,front,_,_,_,row,tail⟩ := path.out
  exact ⟨m,out,t,path.law,path.path.pc,path.cursor,path.remaining,src,dst,front,row,tail,reads⟩

#print axioms fixture_table
#print axioms host
#print axioms relocated_last
#print axioms interior_pick

end Boundary
end CVPRelease.NextTurn
