import ExactCVP.ReleaseLayerJoinFixture

/-! # Closed machine tests with concrete chronological triples and words -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerJoin.Tests
open RouteKeysRAM (Table)
open RouteKeysRAM.Tests (exampleTable empty noCoords signed signed_small window sentinel)

def Check (a : Table) (triples coords paths : List ℤ) : Prop :=
  Runs (window a) middle (start a 0) (middleTicks a) (middleWrites a buffers) (fun v =>
    MiddleResult a buffers 2 (start a 0) v ∧ v 212 = (paths.length : ℤ) ∧
    WordsAt v 600 triples ∧ WordsAt v 350 coords ∧ WordsAt v 660 paths)

theorem check {a : Table} {triples coords paths : List ℤ} (h : Fits a)
    (keys : Middle.words (hits a) = triples)
    (coeff : cw ((hits a).map (EmitPairs.pair a.X)) = coords)
    (routes : (hits a).map (fun t => (EmitPairs.route a.R 4 t : ℤ)) = paths) :
    Check a triples coords paths := by
  subst triples coords paths
  apply (middle_run (middleSpace h) (entry h 0)).result
  intro v _ r
  rw [List.length_map]
  exact ⟨r,r.emitted.input.args.count,r.triples,r.emitted.words⟩

def RootCheck (a : Table) (B i left : ℕ) (triples coords paths : List ℤ) : Prop :=
  Runs (window a) root (start a B) (rootTicks a B) (rootWrites a buffers B) (fun v =>
    RootResult a buffers 2 B (start a B) v ∧ v 212 = (paths.length : ℤ) ∧
    v 202 = (i : ℤ) ∧ v 204 = (left : ℤ) ∧
    WordsAt v 600 triples ∧ WordsAt v 350 coords ∧ WordsAt v 660 paths)

theorem rootCheck {a : Table} {B i left : ℕ} {triples coords paths : List ℤ}
    (h : Fits a) (cap : B ≤ 6) (size : B*a.n ≤ 50) (level : a.j = 0)
    (events : (Chronology.rootPass (Middle.byHome a.key) a.side B).events = i)
    (unused : B - (topHits a B).length = left)
    (keys : Middle.words (topHits a B) = triples)
    (coeff : cw ((topHits a B).map (EmitPairs.pair a.X)) = coords)
    (routes : (topHits a B).map (fun t => (EmitPairs.route a.R 4 t : ℤ)) = paths) :
    RootCheck a B i left triples coords paths := by
  subst triples coords paths i left
  apply (root_run (rootSpace h cap size) (entry h B) (quota a B) level).result
  intro v _ r
  rw [List.length_map]
  exact ⟨r,r.emitted.input.args.count,r.events,r.remaining,r.triples,r.emitted.words⟩

/-- ID 2 is a repeated right occurrence. ID 3 triggers with ID 0, even
though reversal gives ID 2 priority in the sorted run. The larger route
label emits first. The second pair is triggered on the other side. -/
def mixed := exampleTable 0 1 1 6
  (fun i _ => if i.val = 0 then -7 else if i.val = 1 then -2 else if i.val = 2 then 11
    else if i.val = 3 then -3 else if i.val = 4 then 6 else 3)
  (fun i => Fin.elim0 i)
  (fun i => if i.val = 0 ∨ i.val = 2 then 9 else if i.val = 1 then 4
    else if i.val = 4 then 5 else 8)

theorem mixedFits : Fits mixed := by
  constructor
  · constructor <;> decide
  all_goals decide

theorem reversed : Check mixed [3,3,0,4,1,4] [-5,2] [2,1] := by
  apply check mixedFits <;> decide

theorem noRows : Check empty [] [] [] := by
  apply check
  · constructor
    · constructor <;> decide
    all_goals decide
  all_goals decide

theorem zeroStride : Check noCoords [1,0,1] [] [0] := by
  apply check
  · constructor
    · constructor <;> decide
    all_goals decide
  all_goals decide

/-- The signed, nontrivial shear fixture has one physical hit and a
nonzero quotient. Check all 16 coordinates, including the final one. -/
theorem signedRows : Check (signed 1) [1,0,1]
    [-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3] [1] := by
  apply check ⟨signed_small 1,by decide,by decide⟩ <;> decide

def burst := exampleTable 0 1 0 5 (fun i _ => 2*(i.val : ℤ)-6)
  (fun i => Fin.elim0 i) (fun i => if i.val < 3 then 0 else 1)

theorem burstFits : Fits burst := by
  constructor
  · constructor <;> decide
  all_goals decide

theorem zeroQuota : RootCheck burst 0 0 0 [] [] [] := by
  apply rootCheck burstFits <;> decide

theorem clipped : RootCheck burst 5 5 0 [3,0,3,3,1,3,3,2,3,4,0,4,4,1,4]
    [-3,-2,-1,-2,-1] [0,0,0,0,0] := by
  apply rootCheck burstFits <;> decide

theorem moreThanRows : RootCheck burst 6 5 0 [3,0,3,3,1,3,3,2,3,4,0,4,4,1,4,4,2,4]
    [-3,-2,-1,-2,-1,0] [0,0,0,0,0,0] := by
  apply rootCheck burstFits <;> decide

theorem unused : RootCheck (signed 0) 3 3 2 [1,0,1]
    [-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3] [1] := by
  apply rootCheck ⟨signed_small 0,by decide,by decide⟩ <;> decide

theorem dirty :
    start mixed 0 22 = sentinel ∧ start mixed 0 212 = sentinel ∧
    start mixed 0 218 = sentinel ∧ start mixed 0 256 = sentinel ∧
    start mixed 0 350 = sentinel ∧ start mixed 0 520 = sentinel ∧
    start mixed 0 580 = sentinel ∧ start mixed 0 600 = sentinel ∧
    start mixed 0 620 = sentinel ∧ start mixed 0 660 = sentinel ∧
    start burst 5 219 = sentinel := by
  simp only [start,Finsupp.onFinset_apply,cell,RouteKeysRAM.Tests.image]
  decide

def caller : Image := (List.replicate 11 .halt ++ middleCode 11) ++ [.halt]

noncomputable def initial : CPU where
  mem := start mixed 0
  pc := 11
  time := 37
  peak := LinftySVP.Algorithm.space (start mixed 0)
  halted := false

/-- The supported execution returns just before the caller's halt.
Register 119 keeps its dirty value throughout. -/
theorem placed :
    ∃ z k, MiddlePhysical (window mixed) caller initial mixed buffers 2 (ids mixed) z k ∧
      execute caller (k+101) initial = PMF.pure z ∧ z.pc = 441 ∧ z.halted = false ∧
      z.mem 212 = 2 ∧ z.mem 350 = -5 ∧ z.mem 661 = 1 ∧
      ∀ j ≤ k+101, ∀ v ∈ (execute caller j initial).support, v.mem 119 = sentinel := by
  have code : At caller 11 (middleCode 11) :=
    (LinftySVP.Algorithm.Structured.At.self caller).left.right
  obtain ⟨z,k,r⟩ := middle_placed (s := initial) (middleSpace mixedFits) (entry mixedFits 0) rfl code
  have len : (hits mixed).length = 2 := by decide
  have cost : middleSteps mixed k = k+101 := by rw [middleSteps,len]; rfl
  have e := r.returned.value.emitted
  have first := e.read ⟨0,by decide⟩
  have second := e.read ⟨1,by decide⟩
  refine ⟨z,k,r,cost ▸ r.returned.span.run,r.returned.pc,r.returned.live,
    e.input.args.count.trans (by rw [len]; rfl),(first.1 ⟨0,by decide⟩).trans (by decide),
    second.2.trans (by decide),?_⟩
  intro j hj v hv
  have same := (r.saved j (hj.trans_eq cost.symm) v hv).2.1 119 (.inl (by decide))
  exact same.trans (by rfl)

/-- All arrivals occupy the same side of one key. The scan still
overwrites the dirty count, and emission takes its empty branch. -/
def oneSide := exampleTable 0 1 1 4 (fun i _ => 2*(i.val : ℤ))
  (fun i => Fin.elim0 i) (fun _ => 8)

theorem noMatches : Check oneSide [] [] [] := by
  apply check
  · constructor
    · constructor <;> decide
    all_goals decide
  all_goals decide

def rootCaller : Image := (List.replicate 7 .halt ++ rootCode 7) ++ [.halt]

noncomputable def rootInitial : CPU where
  mem := start burst 5
  pc := 7
  time := 21
  peak := LinftySVP.Algorithm.space (start burst 5)
  halted := false

/-- The quota copy, clipped debit and count are checked at different
instruction boundaries inside an actual placement. -/
theorem placedRoot :
    ∃ (z u y : CPU) (k : ℕ), RootPhysical (window burst) rootCaller rootInitial
      burst buffers 2 5 (ids burst) z k ∧
      execute rootCaller (2+k) rootInitial = PMF.pure u ∧ u.mem 219 = 5 ∧ u.mem 204 = 0 ∧
      execute rootCaller (2+k+13) rootInitial = PMF.pure y ∧ y.mem 212 = 5 ∧
      execute rootCaller (2+(k+220)) rootInitial = PMF.pure z ∧ z.mem 212 = 5 ∧
      z.mem 204 = 0 ∧ z.pc = 445 ∧ z.halted = false := by
  have code : At rootCaller 7 (rootCode 7) :=
    (LinftySVP.Algorithm.Structured.At.self rootCaller).left.right
  obtain ⟨z,k,r⟩ := root_placed (s := rootInitial)
    (rootSpace (B := 5) burstFits (by decide) (by decide)) (entry burstFits 5)
    (quota burst 5) rfl rfl code
  obtain ⟨w,u,y,save,scan,_,initialB,left,ready,fired⟩ := r.joins
  have len : (topHits burst 5).length = 5 := by decide
  have cost : rootSteps burst 5 k = 2+(k+220) := by rw [rootSteps,len]; rfl
  have out := r.returned.value
  exact ⟨z,u,y,k,r,follow save.span.run scan.span.run,initialB,left.trans (by rw [len]; rfl),
    ready,fired.input.args.count.trans (by rw [len]; rfl),cost ▸ r.returned.span.run,
    out.emitted.input.args.count.trans (by rw [len]; rfl),out.remaining.trans (by rw [len]; rfl),
    r.returned.pc,r.returned.live⟩

end CVPRelease.LayerJoin.Tests
