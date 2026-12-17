import ExactCVP.ReleaseTurnWinnerSingle

/-!
# Placed boundary checks in arbitrary ambient memory

The cleared one-dimensional instance has matrix entry 1 and target -2.
The incoming coefficient shares word 265 with the matrix and the change
table. The old coefficient at 267 ends exactly at the frontier. Register
220 ranges over signed integers of unrestricted magnitude.
-/
namespace CVPRelease.TurnWinner.Test

open LinftySVP.Algorithm (Memory Program State init init_wellFormed bits run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff)
open ScoreFold (Row)
open ScoreFold.Test (basis target row vec key_vec cleared)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (squared key)

noncomputable def fixture (s : Memory) (x f r k save : ℤ) : Memory :=
  let a := ((s.update 265 1).update 266 (-2)).update 267 x
  let b := (((a.update 165 1).update 166 1).update 167 265).update 168 266
  let c := ((b.update 169 f).update 170 r).update 171 k
  let d := ((c.update 217 265).update 225 268).update 220 save
  ((d.update 240 1).update 242 37).update 245 265

def candidate := row 265 1

theorem args (s : Memory) (x f r k save : ℤ) :
    Args 268 3 265 266 basis target candidate (fixture s x f r k save) := by
  have hx : bits (clearedX basis target 0 0) ≤ 3 := by rw [cleared.1]; decide
  have hv : bits (clearedV basis target 0) ≤ 3 := by rw [cleared.2]; decide
  refine ⟨⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,⟨by decide,by decide,?_,fun _ => (by decide : bits (1 : ℤ) ≤ 3)⟩,?_⟩
  all_goals first
    | exact fun _ _ => hx
    | exact fun _ => hv
    | (intro i j; fin_cases i; fin_cases j;
        simpa [fixture,Finsupp.update_apply] using cleared.1.symm)
    | (intro i; fin_cases i; simpa [fixture,Finsupp.update_apply] using cleared.2.symm)
    | (intro i; fin_cases i; simp [candidate,row,vec,fixture,Finsupp.update_apply])
    | simp [candidate,row,fixture,Finsupp.update_apply]

theorem changeAt (s : Memory) (x f r k save : ℤ) :
    ChangeAt 37 268 265 (1 : Tiny.Change 1) (fixture s x f r k save) := by
  refine ⟨by decide,by decide,?_,?_,?_,?_⟩
  · simp [fixture,Finsupp.update_apply]
  · simp [fixture,Finsupp.update_apply]
  · simp [fixture,Finsupp.update_apply]
  · intro i j
    fin_cases i; fin_cases j
    simp [fixture,Finsupp.update_apply]

theorem incumbent (s : Memory) (x k save : ℤ) (fit : bits x ≤ 3) (eq : (x+2)^2 = k) :
    Incumbent 268 3 basis target (some (row 267 x)) (fixture s x 1 267 k save) := by
  refine .present ?_ ?_ ?_ ⟨(by decide : 265 ≤ 267),(by decide : 267+1 ≤ 268),?_,fun _ => fit⟩
  · simp [fixture,Finsupp.update_apply]
  · simp [fixture,row,Finsupp.update_apply]
  · simp [fixture,row,key_vec,eq,Finsupp.update_apply]
  · intro i
    fin_cases i
    simp [fixture,row,vec,Finsupp.update_apply]

/-- Equal distance, unequal rows. The scorer sees the incoming pointer
265 and retains 267, while restoring even a very large negative caller word. -/
theorem signed_tie (s : Memory) (save : ℤ) (before after : Program) :
    let a := {init (fixture s (-5) 1 267 9 save) with pc := before.length}
    let host := before ++ code before.length ++ after
    ∃ b, run host 56 a = PMF.pure b ∧ b.pc = before.length+63 ∧ b.halted = false ∧
      b.mem 169 = 1 ∧ b.mem 170 = 267 ∧ b.mem 171 = 9 ∧ b.mem 214 = 265 ∧
      b.mem 212 = 268 ∧ b.mem 220 = save ∧ b.mem 257 = s 257 ∧
      b.mem 265 = 1 ∧ b.mem 267 = -5 ∧ b.mem 268 = s 268 ∧
      b.time ≤ a.time + fee 268 (before.length+63) 3 (bits save) 1 1 := by
  intro a host
  have here : At host a.pc (code a.pc) := placement before after code
  have arg : Args 268 3 265 266 basis target candidate a.mem := args ..
  have old := incumbent s (-5) 9 save (by decide) (by decide)
  have temp : a.mem 220 = save := by
    change fixture s (-5) 1 267 9 save 220 = _
    simp [fixture,Finsupp.update_apply]
  obtain ⟨b,paid,mv,out⟩ := placed arg old (congrArg bits temp).le rfl here le_rfl
  have tie := ScoreFold.Test.tie
  rw [Tiny.score_eq,Tiny.score_eq] at tie
  obtain ⟨win,_,_,_⟩ := out.retain old tie.ge
  rw [ticks_present] at paid
  have same := high out.frame
  refine ⟨b,paid.run_eq,paid.next,mv.live,win.tag,win.ptr,win.val.trans ?_,
    out.incoming.trans arg.ptr,out.frontier,out.restore.trans temp,
    (same 257 (by decide)).trans ?_,(preserve_row arg.row out.frame).data 0,
    (win.row _ rfl).data 0,(same 268 (by decide)).trans ?_,mv.time⟩
  · change key basis target (vec (-5)) = 9
    norm_num [key_vec]
  · simp [a,init,FasterSVP.RAM.init,fixture,Finsupp.update_apply]
  · simp [a,init,FasterSVP.RAM.init,fixture,Finsupp.update_apply]

/-- Strictly better score, changing both pointer and key. -/
theorem better (s : Memory) (save : ℤ) :
    Runs (window 268 3 (bits save) 1 1) text (fixture s 3 1 267 25 save) 56 writes (fun b =>
      b 169 = 1 ∧ b 170 = 265 ∧ b 171 = 9 ∧ b 212 = 268 ∧ b 220 = save ∧ b 267 = 3) := by
  have old := incumbent s 3 25 save (by decide) (by decide)
  have temp : fixture s 3 1 267 25 save 220 = save := by simp [fixture,Finsupp.update_apply]
  obtain ⟨_,tr,out⟩ := path (args ..) old (congrArg bits temp).le
  have lt := ScoreFold.Test.tie.trans_lt ScoreFold.Test.improve
  rw [Tiny.score_eq,Tiny.score_eq] at lt
  obtain ⟨win,_⟩ := out.replace old lt
  rw [ticks_present] at tr
  exact tr.runs ⟨win.tag,win.ptr,win.val.trans (by norm_num [cached,candidate,row,key_vec]),
    out.frontier,out.restore.trans temp,(high out.frame 267 (by decide)).trans
      ((old.row _ rfl).data 0)⟩

/-- A present zero key is distinct from an empty cache. -/
theorem zero_key (s : Memory) (save : ℤ) :
    Runs (window 268 3 (bits save) 1 1) text (fixture s (-2) 1 267 0 save) 56 writes
      (fun b => b 169 = 1 ∧ b 170 = 267 ∧ b 171 = 0 ∧ b 220 = save) := by
  have old := incumbent s (-2) 0 save (by decide) (by decide)
  have temp : fixture s (-2) 1 267 0 save 220 = save := by simp [fixture,Finsupp.update_apply]
  obtain ⟨_,tr,out⟩ := path (args ..) old (congrArg bits temp).le
  have le : squared basis target (vec (-2)) ≤ squared basis target (vec 1) := by
    apply (CVPBase.Distance.key_le_iff ..).mp
    norm_num [key_vec]
  obtain ⟨win,_,_,_⟩ := out.retain old le
  rw [ticks_present] at tr
  exact tr.runs ⟨win.tag,win.ptr,win.val.trans (by norm_num [cached,row,key_vec]),
    out.restore.trans temp⟩

/-- Arbitrary garbage in the old three registers, shared read-only storage,
and a physical fallthrough past FINISH in an arbitrary embedding. -/
theorem dirty_single (s : Memory) (x f r k save : ℤ) (before after : Program) :
    let a := {init (fixture s x f r k save) with pc := before.length}
    let host := before ++ singleCode before.length ++ after
    ∃ b, run host 62 a = PMF.pure b ∧ b.pc = before.length+68 ∧
      b.mem 169 = 1 ∧ b.mem 170 = 265 ∧ b.mem 171 = 9 ∧
      b.mem 202 = 265 ∧ b.mem 204 = 268 ∧ b.mem 212 = 268 ∧ b.mem 220 = save ∧
      b.mem 240 = 1 ∧ b.mem 242 = 37 ∧ b.mem 245 = 265 ∧ b.mem 265 = 1 ∧
      SearchFork.Output 37 9 (1 : Tiny.Change 1) (vec 1) b := by
  intro a host
  have here : At host a.pc (singleCode a.pc) := placement before after singleCode
  have arg : Args 268 3 265 266 basis target candidate a.mem := args ..
  obtain ⟨b,eq,pc,_,out,table,result⟩ :=
    single arg (changeAt ..) (init_wellFormed _) rfl here
  refine ⟨b,eq,pc,out.cache.tag,out.cache.ptr,out.cache.val.trans ?_,out.source,out.dest,
    out.clean,out.saved.trans ?_,table.rank,table.len,table.base,(out.cache.row _ rfl).data 0,result⟩
  · norm_num [cached,candidate,row,key_vec]
  · simp [a,init,FasterSVP.RAM.init,fixture,Finsupp.update_apply]

#print axioms args
#print axioms incumbent
#print axioms changeAt
#print axioms signed_tie
#print axioms better
#print axioms zero_key
#print axioms dirty_single

end CVPRelease.TurnWinner.Test
