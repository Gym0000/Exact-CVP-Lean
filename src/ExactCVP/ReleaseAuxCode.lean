import ExactCVP.ReleaseAuxEdge

/-! # The fixed instruction image for one ascending edge -/
namespace CVPRelease.AuxSeal
open AuxEntry (Job Valid Execution plan Input)
open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis Coeff)
open ForestLoop (Batch)
open FlagImage (Local Stage)
open SpineLaw (Rows)
open CVPRelease.Flow (Exit)

variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {s a z v u : State} {P : Program}

def prelude (pc : ℕ) := AuxEntry.program pc ++
  (AuxChart.program (pc+1082) ++ AuxPublish.program (pc+1305))

def program (pc : ℕ) := prelude pc ++ AuxWalk.program (pc+1353)

theorem prelude_length (pc : ℕ) : (prelude pc).length = 1353 := by
  rw [prelude,List.length_append,List.length_append,AuxEntry.length,AuxChart.length,AuxPublish.length]

theorem length (pc : ℕ) : (program pc).length = 5013 := by
  rw [program,List.length_append,prelude_length,AuxWalk.length]

def setupFee (ok : Valid j) (pc : ℕ) :=
  AuxEntry.price ok pc +
  AuxChart.cost j.cols j.rhs j.den j.cut_le (plan ok).next (pc+1082) +
  AuxPublish.cost (problem ok) (next ok) j.cur.result.index (pc+1305) (j.rows.length:ℤ)

noncomputable def price (ok : Valid j) (L pc : ℕ) :=
  setupFee ok pc +
    AuxWalk.price (args ok) j.basis j.point j.cur.variance (child ok)
      (problem ok) (ports ok) L (pc+1353)

structure Built (ok : Valid j) (P : Program) (s z : State) : Prop where
  work : ∃ k v u, Execution ok P s v k ∧
    AuxChart.Done j.basis j.point j.cut_le (plan ok).next v u ∧
    AuxPublish.Published (problem ok) (next ok) j.cur.result.index u z

theorem build (ok : Valid j) (input : Input j s) (site : Guest.Placed P s.pc (prelude s.pc)) :
    ∃ z, Local P s z (setupFee ok s.pc) ∧ z.pc = s.pc+1353 ∧ Built ok P s z := by
  unfold prelude at site
  obtain ⟨v,k,entry⟩ := AuxEntry.execute ok input (Compile.placed_left site)
  obtain ⟨a,_,out⟩ := entry.finished
  have more := Compile.placed_right site
  rw [AuxEntry.length,← entry.pc] at more
  obtain ⟨u,step,pc,chart⟩ := AuxChart.execute out ok.projected.1 ok.projected.2
    entry.localRun.live (Compile.placed_left more)
  have tail := Compile.placed_right more
  have here : u.pc = s.pc+1305 := by rw [pc,entry.pc]
  rw [AuxChart.length,← pc,← here] at tail
  obtain ⟨z,mv,loc,pub⟩ := AuxPublish.execute (publish entry chart) step.live tail
  have count : u.mem 150 = (j.rows.length:ℤ) :=
    (chart.bank _ (by decide) (by decide) (by decide)).trans out.keep.2.2
  rw [entry.pc] at step
  rw [here,count] at mv
  exact ⟨z,(entry.localRun.join step).join mv,by rw [loc,here],k,v,u,entry,chart,pub⟩

theorem base (ok : Valid j) : j.free ≤ next ok :=
  j.extent.trans ((earlier ok).1.trans (earlier ok).2)

theorem Built.keep (done : Built ok P s z) :
    z.mem 159 = s.mem 159 ∧ ∀ i, 257 ≤ i → i < j.free → z.mem i = s.mem i := by
  obtain ⟨_,v,u,entry,chart,pub⟩ := done.work
  refine ⟨(pub.kept.stable _ (by decide) (by decide)).trans
    ((chart.bank _ (by decide) (by decide) (by decide)).trans (anchor entry)),?_⟩
  intro i lo lt
  have prior := lt.trans_le (j.extent.trans (earlier ok).1)
  exact (pub.kept.old i lo (lt.trans_le (base ok))).trans
    ((chart.earlier i lo prior).trans (entry.keep.prior i lo lt))

def step (ok : Valid j) := ForestSwitch.step (args ok) j.basis j.point j.cur.variance (child ok)
def last (ok : Valid j) := (args ok).f + AuxFinish.growth (Batch.fromArgs (args ok)) (step ok)

noncomputable def wideLaw (ok : Valid j) :=
  (AuxWalk.raw (args ok) j.basis j.point j.cur.variance (child ok)).map (problem ok).select

theorem Built.walk (done : Built ok P s z) (live : z.halted = false)
    (site : Guest.Placed P z.pc (AuxWalk.program z.pc)) :
    ∃ μ, Stage P z (AuxWalk.price (args ok) j.basis j.point j.cur.variance (child ok)
      (problem ok) (ports ok) P.length z.pc) (wideLaw ok)
      (AuxFinish.Done (Batch.fromArgs (args ok)) (problem ok) z.mem (step ok) (z.pc+3660)) μ := by
  obtain ⟨_,v,u,entry,chart,pub⟩ := done.work
  obtain ⟨input,count,table⟩ := ready entry chart pub
  have high := ok.layout.front.trans (base ok)
  have saved : (problem ok).Saved ((args ok).f-8) z.mem := by
    change (problem ok).Saved (next ok+8-8) z.mem
    rw [Nat.add_sub_cancel];exact pub.saved
  obtain ⟨μ,run,_⟩ := AuxWalk.execute (x:=args ok) (D:=problem ok) (A:=j.basis) (t:=j.point)
    (Q:=j.cur.variance) (xs:=child ok) (ForestArgs.emit_valid ok.positive) ok.step.1.symm
    (high.trans (Nat.le_add_right ..)) input pub.clean count table saved live site
  exact ⟨μ,run⟩

#print axioms prelude
#print axioms program
#print axioms length
#print axioms build
#print axioms Built.keep
#print axioms Built.walk
end CVPRelease.AuxSeal
