import ExactCVP.ReleaseGroupWinnerCases

/-!
# Signed boundary executions

For B = [1/2] and t = [-1] the cleared inputs are 1 and -2. The
new row [1] shares the matrix word at 265. The old row at 267 ends
exactly at the frontier. All unrelated words come from arbitrary memory.
-/

namespace CVPRelease.GroupWinner.Test

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory Program State init run bits)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose (Runs)
open ScoreFold.Test (basis target vec row cleared key_vec)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (key)

noncomputable def fixture (s : Memory) (c : Schedule) (v j : ℕ) (x f r k : ℤ) : Memory :=
  let d := ((s.update 265 1).update 266 (-2)).update 267 x
  let a := (((d.update 165 1).update 174 1).update 181 265).update 182 266
  let b := (((a.update 178 v).update 188 c.h).update 172 j).update 186 1
  let u := (b.update 111 268).update 214 265
  ((u.update 183 f).update 184 r).update 185 k

def candidate := row 265 1

theorem args (s : Memory) (c : Schedule) (v j : ℕ) (x f r k : ℤ) :
    Args c 268 3 265 266 v j 0 basis target candidate (fixture s c v j x f r k) := by
  have hx : bits (clearedX basis target 0 0) ≤ 3 := by rw [cleared.1]; decide
  have hv : bits (clearedV basis target 0) ≤ 3 := by rw [cleared.2]; decide
  refine ⟨⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,⟨by decide,by decide,?_,fun _ => (by decide : bits (1 : ℤ) ≤ 3)⟩,?_,?_,?_,?_,?_⟩
  all_goals first
    | exact fun _ _ => hx
    | exact fun _ => hv
    | (intro a b; fin_cases a; fin_cases b;
        simpa [fixture, Finsupp.update_apply] using cleared.1.symm)
    | (intro a; fin_cases a; simpa [fixture, Finsupp.update_apply] using cleared.2.symm)
    | (intro a; fin_cases a; simp [candidate, row, vec, fixture, Finsupp.update_apply])
    | simp [candidate, row, fixture, Finsupp.update_apply]

theorem incumbent (s : Memory) (c : Schedule) (v j : ℕ) (x k : ℤ)
    (fit : bits x ≤ 3) (eq : (x+2)^2 = k) :
    Incumbent 268 3 basis target (some (row 267 x)) (fixture s c v j x 1 267 k) := by
  refine ⟨?_,?_,?_,(by decide : 265 ≤ 267),(by decide : 267+1 ≤ 268),?_,fun _ => fit⟩
  · simp [fixture]
  · simp [fixture, row, Finsupp.update_apply]
  · simp [fixture, row, key_vec, eq]
  · intro a
    fin_cases a
    simp [fixture, row, vec, Finsupp.update_apply]

/-- On the last group the old [-5] and new [1] both have key nine.
The physical run retains 267, even with an arbitrary prefix and suffix.
The old contents of 135, 215 and the rest of scratch are unrestricted. -/
theorem equal_score (s : Memory) (c : Schedule) (v j : ℕ) (before after : Program) :
    let a := {init (fixture s c v j (-5) 1 267 9) with pc := before.length}
    let P := before ++ code before.length ++ after
    ∃ b, run P 58 a = PMF.pure b ∧ b.pc = before.length + 65 ∧ b.halted = false ∧
      b.mem 183 = 1 ∧ b.mem 184 = 267 ∧ b.mem 185 = 9 ∧ b.mem 267 = -5 ∧ b.mem 265 = 1 ∧
      b.mem 173 = 268 ∧ b.mem 172 = ((j+1 : ℕ) : ℤ) ∧ b.mem 186 = 0 ∧
      b.mem 132 = 1 ∧ b.mem 133 = (c.h : ℤ) ∧ b.mem 134 = (v : ℤ) ∧
      b.mem 135 = s 135 ∧ b.mem 268 = s 268 ∧
      b.time ≤ a.time + fee c 268 (before.length+65) 3 1 1 v (j+1) := by
  intro a P
  have here : At P a.pc (code a.pc) := placement before after
  have entry : Args c 268 3 265 266 v j 0 basis target candidate a.mem := args ..
  have old := incumbent s c v j (-5) 9 (by decide) (by decide)
  obtain ⟨b,exec,post,win,_,_,_⟩ := no_move entry old ScoreFold.Test.tie rfl here le_rfl
  have endRegs := post.restored
  have stable : b.mem 135 = s 135 := post.balance.trans (by
    change fixture s c v j (-5) 1 267 9 135 = _
    simp [fixture, Finsupp.update_apply])
  have beyond : b.mem 268 = s 268 := (post.arrays _ (by decide)).trans (by
    change fixture s c v j (-5) 1 267 9 268 = _
    simp [fixture, Finsupp.update_apply])
  exact ⟨b,exec.run_eq,exec.next,exec.live,win.1,win.2.1,
    win.2.2.1.trans (by norm_num [row,key_vec]),win.2.2.2.data 0,
    (entry.row.frame post.frame).data 0,endRegs.frontier,endRegs.index,endRegs.remaining,
    endRegs.cols,endRegs.param,endRegs.count,stable,beyond,exec.bill⟩

/-- First group and last group coincide. The old zero key does not prevent
installation of the nonzero new key. -/
theorem empty (s : Memory) (c : Schedule) (v : ℕ) :
    let a := fixture s c v 0 (-5) 0 0 0
    Runs (window c 268 3 1 1 v 1) text a 59 writes (fun u =>
      u 183 = 1 ∧ u 184 = 265 ∧ u 185 = 9 ∧ u 172 = 1 ∧ u 186 = 0 ∧ u 135 = s 135) := by
  intro a
  have old : Incumbent 268 3 basis target none a := by
    simp [Incumbent, a, fixture, Finsupp.update_apply]
  obtain ⟨_,tr,out⟩ := path (args s c v 0 (-5) 0 0 0) old
  rw [ticks_empty] at tr
  obtain ⟨on,ptr,k,_⟩ := out.install
  exact tr.runs ⟨on,ptr,k.trans (by norm_num [candidate,row,key_vec]),
    out.restored.index,out.restored.remaining,out.balance.trans (by simp [fixture,Finsupp.update_apply])⟩

/-- A strict improvement over [3] changes the actual old pointer. -/
theorem better (s : Memory) (c : Schedule) (v j : ℕ) :
    Runs (window c 268 3 1 1 v (j+1)) text (fixture s c v j 3 1 267 25) 58 writes (fun u =>
      u 183 = 1 ∧ u 184 = 265 ∧ u 185 = 9 ∧ u 267 = 3 ∧ u 186 = 0) := by
  have old := incumbent s c v j 3 25 (by decide) (by decide)
  obtain ⟨_,tr,out⟩ := path (args s c v j 3 1 267 25) old
  rw [ticks_present] at tr
  have lt : Tiny.score basis target candidate.2 < Tiny.score basis target (row 267 3).2 :=
    ScoreFold.Test.tie.trans_lt ScoreFold.Test.improve
  obtain ⟨⟨on,ptr,k,_⟩,_⟩ := out.replace old lt
  exact tr.runs ⟨on,ptr,k.trans (by norm_num [candidate,row,key_vec]),
    (out.arrays _ (by decide)).trans (old.2.2.2.data 0),out.restored.remaining⟩

#print axioms args
#print axioms incumbent
#print axioms equal_score
#print axioms empty
#print axioms better

end CVPRelease.GroupWinner.Test
