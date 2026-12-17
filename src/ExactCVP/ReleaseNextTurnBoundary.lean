import ExactCVP.ReleaseNextTurnLink

/-! # Boundary executions and chronological multiplicities -/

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

variable {X Y N f d F n L x y : ℕ} {s : State} {P : Program} {e : Exits} {q u : Grid.Width}

/-- Even a negative or oversized stale cursor cannot cause a load.
The same fuel works for arbitrary initial time and peak. -/
theorem exhausted (m : Memory) (time peak : ℕ) (post : Program) (e : Exits) (junk : ℤ) :
    let pre : Program := List.replicate 1024 .halt
    let H := pre ++ code 1024 e ++ post
    let a : State := ⟨1024,(m.update 150 junk).update 151 0,false,time,peak⟩
    ∃ t, run H 3 a = PMF.pure t ∧ t.pc = e.donePC ∧ t.halted = false ∧
      t.mem 150 = junk ∧ t.mem 151 = 0 ∧ t.mem 257 = m 257 ∧
      Chunks.Follows H a [none,none,none] ∧ SameOutside {20} a.mem t.mem ∧
      Local H a t (budget (doneBits 1024 e.donePC) 3) := by
  intro pre H a
  have site : At H a.pc (code a.pc e) := by
    have placed := embedded pre post e
    rw [show pre.length = 1024 by exact List.length_replicate] at placed
    exact placed
  obtain ⟨t,path,paid,_,left,ptr⟩ := done (by simp [a]) rfl site
  have frame := path.toPaid.frame
  exact ⟨t,path.law,path.pc,path.live,by rw [ptr]; simp [a,Finsupp.update_apply],left,
    (frame 257 (by decide)).trans (by simp [a,Finsupp.update_apply]),path.follows,frame,paid⟩

/-- Zero cold, hot, copy, label and rank counters. The unconditional
fallback still consumes its three zero words. -/
theorem all_zero (out : TurnTable.Result 0 0 0 0 0 258 s.mem)
    (rank : s.mem 240 = 0) (labels : s.mem 122 = 0) (clean : Guest.Clean 261 s.mem)
    (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, run P 15 s = PMF.pure t ∧ t.pc = e.pickedPC ∧
      t.mem 150 = 261 ∧ t.mem 151 = 0 ∧ t.mem 217 = 261 ∧ t.mem 225 = 261 ∧
      t.mem 212 = 261 ∧ t.mem 122 = 0 ∧ Guest.Clean 261 t.mem ∧
      read t.mem = [] ∧ Chunks.Follows P s ((Action.pick 261 0).trace 258) ∧
      (Action.pick 261 0).loads 258 = [.read 258 0,.read 259 0,.read 260 0] := by
  have empty : Rows s.mem 0 [] := by intro i hi; simp at hi
  have tab : Table s.mem 0 [] 0 [] 0 258 [fallback] := of_result out le_rfl empty empty
  obtain ⟨t,path⟩ := picked (n:=0) tab.head (F:=261) out.next rank (by decide) clean live here
  obtain ⟨src,dst,free,_,_,_,_,tail⟩ := path.out
  have zero : t.mem 151 = 0 := path.remaining
  refine ⟨t,path.law,path.path.pc,path.cursor,zero,src,dst,free,
    (path.preserved.low 122 (by decide) (by decide)).trans labels,tail,?_,path.path.follows,rfl⟩
  simp [TurnTable.read,zero]

/-- No hot source is read. An arbitrary old 156 and 157 survive. -/
theorem cold_only (out : TurnTable.Result 258 1 Y 0 N 260 s.mem)
    (row : Row s.mem 258 (2,4)) (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, run P 18 s = PMF.pure t ∧ t.pc = e.directPC ∧ t.mem 150 = 263 ∧ t.mem 151 = 1 ∧
      t.mem 152 = 2 ∧ t.mem 153 = 4 ∧ t.mem 154 = 0 ∧ t.mem 155 = 1 ∧
      t.mem 156 = s.mem 156 ∧ t.mem 157 = s.mem 157 ∧ t.mem 212 = 266 ∧
      read t.mem = [fallback] ∧ Chunks.Follows P s ((Action.direct 258 (2,4)).trace 260) := by
  have rows : Rows s.mem 258 [(2,4)] := by
    intro i hi
    have : i = 0 := by simp at hi; omega
    subst i
    exact row
  have empty : Rows s.mem Y [] := by intro i hi; simp at hi
  have tab := of_result out (by decide) rows empty
  rw [List.length_nil,TurnTable.no_hot] at tab
  have table : Table s.mem 258 [(2,4)] Y [] N 260 [⟨1,258,0⟩,fallback] := tab
  obtain ⟨t,path⟩ := direct table.head row live here
  have ready : current s.mem [⟨1,258,0⟩,fallback] = .direct 258 (2,4) := by
    simp [current,resolve,row.pair_eq]
  obtain ⟨same,_,pair,tol,_⟩ := path.out
  have front := out.next
  simp [TurnTable.count] at front
  have after := table.after (t:=t) (P:=P) (e:=e) (by rw [ready]; exact path)
  exact ⟨t,path.law,path.path.pc,path.cursor,path.remaining,pair.1,pair.2,tol.1,tol.2,
    path.frame _ (by rw [Action.writes]; decide),path.frame _ (by rw [Action.writes]; decide),
    same.trans front,after.read_eq,path.path.follows⟩

/-- Equal rational values have different unreduced words. The second
pair is loaded first and the first denominator survives multiplication. -/
theorem last_hot (head : Head d 0 ⟨2,x,y⟩ s.mem)
    (cold : Row s.mem x (2,4)) (warm : Row s.mem y (3,6)) (tags : s.mem 122 = (L:ℤ))
    (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, run P 21 s = PMF.pure t ∧ t.pc = e.hotPC ∧ t.mem 150 = ((d+3:ℕ):ℤ) ∧
      t.mem 151 = 0 ∧ t.mem 152 = 3 ∧ t.mem 153 = 6 ∧ t.mem 156 = 2 ∧ t.mem 157 = 4 ∧
      t.mem 154 = (L:ℤ)*2 ∧ t.mem 155 = 4 ∧ t.mem 212 = s.mem 212 ∧
      GridArgs.ratioAt t.mem 152 = GridArgs.ratioAt t.mem 156 ∧
      GridArgs.ratioAt t.mem 154 = GridArgs.margin s.mem (GridSolve.decode (2,4)) ∧
      Chunks.Follows P s ((Action.hot x y (2,4) (3,6) L).trace d) ∧
      (Action.hot x y (2,4) (3,6) L).loads d =
        [.read d 2,.read (d+1) x,.read (d+2) y,.read y 3,.read (y+1) 6,.read x 2,.read (x+1) 4] := by
  obtain ⟨t,path⟩ := hot head cold warm tags live here
  obtain ⟨same,_,_,pair,first,tol,_,_,_,_,a,b,margin,_⟩ := path.out
  refine ⟨t,path.law,path.path.pc,path.cursor,path.remaining,pair.1,pair.2,first.1,first.2,
    ?_,tol.2,same,?_,margin,path.path.follows,rfl⟩
  · rw [tol.1,Nat.cast_mul]
    rfl
  · rw [a,b,GridSolve.decode_eq,GridSolve.decode_eq]
    norm_num

theorem zero_copies (X Y h : ℕ) : requests X 2 Y h 0 =
    [TurnTable.direct X 0, TurnTable.direct X 1, fallback] := (TurnTable.no_copies ..).1

theorem duplicates :
    ordered [(2,4),(2,4)] [(3,6)] 2 (fun _ => 0) (fun _ _ => 0) (0:ℕ) =
      [0,0,0,0,0,0,0] ∧
    TurnTable.encode (requests 258 2 262 1 2) =
      [1,258,0, 1,260,0, 0,0,0, 2,258,262, 2,258,262, 2,260,262, 2,260,262] :=
  ⟨rfl,rfl⟩

/-- Equal pointers still cause four loads. With zero labels the physical
tolerance has a zero numerator and the original nonunit denominator. -/
theorem alias_zero_margin (head : Head d 0 ⟨2,x,x⟩ s.mem) (row : Row s.mem x (6,8))
    (tags : s.mem 122 = 0) (live : s.halted = false) (here : At P s.pc (code s.pc e)) :
    ∃ t, run P 21 s = PMF.pure t ∧ t.pc = e.hotPC ∧ t.mem 151 = 0 ∧
      PairAt t.mem 152 (6,8) ∧ PairAt t.mem 156 (6,8) ∧ PairAt t.mem 154 (0,8) ∧
      GridArgs.ratioAt t.mem 154 = 0 ∧
      Chunks.Follows P s ((Action.hot x x (6,8) (6,8) 0).trace d) ∧
      ((Action.hot x x (6,8) (6,8) 0).trace d).filterMap id =
        [.read d 2,.read (d+1) x,.read (d+2) x,
          .read x 6,.read (x+1) 8,.read x 6,.read (x+1) 8] := by
  obtain ⟨t,path⟩ := hot (L:=0) head row row tags live here
  obtain ⟨_,_,_,q,u,tol,_⟩ := path.out
  refine ⟨t,path.law,path.path.pc,path.remaining,q,u,tol,?_,path.path.follows,rfl⟩
  rw [ratio tol,GridSolve.decode_eq]
  simp

/-- Equal scores retain the earliest occurrence, including the zero candidate.
Here the actions come from the resident materialized table. -/
theorem equality (out : TurnTable.Result X 1 Y 1 1 f s.mem)
    (cold : Rows s.mem X [q]) (warm : Rows s.mem Y [u]) :
    let acts := TurnTable.actions s.mem (fun _ => PMF.pure 7) (fun _ _ => PMF.pure 8) (0:ℕ)
    FirstFold.run (fun _ => 0 : ℕ → ℕ) acts = PMF.pure (some 7) ∧
      FirstFold.run (fun a => if a = 7 then 1 else 0 : ℕ → ℕ) acts = PMF.pure (some 0) := by
  intro acts
  have seq : FirstFold.seqP acts = PMF.pure [7,0,8] := by
    unfold acts
    rw [out.laws cold.data warm.data]
    change FirstFold.seqP [PMF.pure 7,PMF.pure 0,PMF.pure 8] = _
    simp [FirstFold.seqP,PMF.pure_bind]
  rw [FirstFold.run,FirstFold.run,seq,PMF.pure_map,PMF.pure_map]
  exact ⟨rfl,rfl⟩

#print axioms exhausted
#print axioms all_zero
#print axioms cold_only
#print axioms last_hot
#print axioms zero_copies
#print axioms duplicates
#print axioms alias_zero_margin
#print axioms equality

end Boundary
end CVPRelease.NextTurn
