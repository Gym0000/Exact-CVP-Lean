import ExactCVP.ReleaseGroupAbort

/-! # From the paired bits to the group loop or the actual empty return -/
namespace CVPRelease.GroupEntry
open LinftySVP.Algorithm (Program State Memory WellFormed)
open CVPRelease.GroupGate (Data Input Outcome Layout)
open FlagImage (Local Stage)
open SmallDispatch (branch branchFee)
open CVPRelease.Flow (Exit)

def test (pc : ℕ) : Program := [.jmpPos 250 (pc+778)]
def arms (pc endPC : ℕ) := test pc ++
  (GroupAbort.first endPC (pc+771) ++ GroupBoot.code (pc+778))
def program (endPC pc : ℕ) := GroupGate.jointProgram pc ++ arms pc endPC

theorem length (endPC pc : ℕ) : (program endPC pc).length = 806 := by
  rw [program,List.length_append,GroupGate.joint_length,arms,List.length_append,List.length_append,
    GroupAbort.first_length,GroupBoot.length];rfl

def pre (D : Data m n) (P : Program) (s : State) :=
  D.jointFuel + D.jointCharge s.mem P.length

def overhead (D : Data m n) (pc endPC : ℕ) :=
  branchFee (pc+778) 1 + (GroupBoot.fee D + GroupAbort.earlyPrice D endPC)

variable {m n k i f pc endPC : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s v y z : State}

structure Entry (D : Data m n) (P : Program) (s : State) (a : D.Draw) (z : State) : Prop where
  ok : D.Pass a
  pc : z.pc = s.pc + 806
  live : z.halted = false
  start : GroupBoot.Initial D a z.mem
  target : z.mem 182 = s.mem 182
  history : ∃ v k, Outcome D P s a v k ∧ ∀ i, 199 < i → z.mem i = v.mem i

structure Miss (D : Data m n) (P : Program) (s : State) (endPC : ℕ) (a : D.Draw) (z : State) : Prop where
  bad : ¬ D.Pass a
  live : z.halted = false
  history : ∃ v k, Outcome D P s a v k ∧ GroupAbort.Cleared endPC (GroupAbort.stop D) v z

def Routed (D : Data m n) (P : Program) (s : State) (endPC : ℕ) (a : D.Draw) (z : State) :=
  Entry D P s a z ∨ Miss D P s endPC a z

theorem unchanged (o : Outcome D P s a v k) (h : ∀ i, 199 < i → z.mem i = v.mem i)
    (i : ℕ) (hi : 256 < i) (before : i < D.p ∨ D.next a ≤ i) : z.mem i = s.mem i :=
  (h i (by omega)).trans (o.frame.high i hi (by tauto))

theorem Entry.high (e : Entry D P s a z) (i : ℕ) (hi : 256 < i)
    (before : i < D.p ∨ (D.plan a).next ≤ i) : z.mem i = s.mem i := by
  obtain ⟨v,k,o,h⟩ := e.history
  exact unchanged o h i hi (by rwa [Data.next,ite_eq_left e.ok])

theorem Miss.high (e : Miss D P s endPC a z) (i : ℕ) (hi : 256 < i)
    (before : i < D.p ∨ GroupAbort.stop D ≤ i) : z.mem i = s.mem i := by
  obtain ⟨v,k,o,h⟩ := e.history
  exact unchanged o h.frame i hi (before.imp_right fun h => (GroupAbort.covers e.bad).trans h)

theorem Entry.clean (e : Entry D P s a z) (l : Layout D) (fresh : Guest.Clean D.p s.mem) :
    Guest.Clean (D.plan a).next z.mem := by
  have le := GroupGate.after_ids D a
  rw [Data.next,ite_eq_left e.ok] at le
  have enough : D.p ≤ (D.plan a).next := D.past.le.trans ((Nat.le_add_right ..).trans le)
  intro i hi
  have := l.high
  exact (e.high _ (by omega) (.inr hi)).trans (fresh _ (enough.trans hi))

theorem Miss.clean (e : Miss D P s endPC a z) (l : Layout D) (fresh : Guest.Clean D.p s.mem) :
    Guest.Clean (GroupAbort.stop D) z.mem := by
  intro i hi
  have := l.high
  have := D.past
  have low : D.p ≤ i := by unfold GroupAbort.stop at hi;omega
  exact (e.high _ (by omega) (.inr hi)).trans (fresh _ low)

theorem choose (l : Layout D) (o : Outcome D P s a v k)
    (here : Guest.Placed P (s.pc+770) (arms s.pc endPC)) :
    ∃ z, Local P v z (overhead D s.pc endPC) ∧ Routed D P s endPC a z := by
  unfold arms at here
  have fetch : P[v.pc]? = some (.jmpPos 250 (s.pc+778)) := by
    rw [o.pc];exact (Compile.placed_left here) 0 (by simp [test])
  have next := Compile.placed_right here
  have stamp : (test s.pc).length = 1 := rfl
  rw [stamp,show s.pc+770+1 = s.pc+771 by rfl] at next
  have flag : v.mem 250 = ((if D.Pass a then 1 else 0:ℕ):ℤ) := by
    rw [o.output.bit]; split <;> rfl
  have bit : (if D.Pass a then 1 else 0:ℕ).size ≤ 1 := by split <;> decide
  obtain ⟨y,jump,mem,dest⟩ := branch 250 (by decide) flag bit o.live fetch
  by_cases ok : D.Pass a
  · rw [ite_eq_left ok,ite_eq_left (by decide)] at dest
    have atBoot := Compile.placed_right next
    rw [GroupAbort.first_length,show s.pc+771+7 = s.pc+778 by rfl,← dest] at atBoot
    have b := GroupBoot.bounded l o ok
    obtain ⟨z,r,run,copy⟩ := Transfers.execute GroupBoot.valid
      (show Transfers.bounded GroupBoot.links (GroupBoot.width D) y.mem by rwa [mem]) jump.live atBoot
    have same : z.mem 182 = s.mem 182 := (r.frame _ GroupBoot.target).trans
      ((congrArg (fun m : Memory => m 182) mem).trans (o.frame.saved _ (by decide) (by decide)))
    have pc : z.pc = s.pc+806 := by rw [r.next,dest];rfl
    rw [mem] at copy
    refine ⟨z,?_,.inl ⟨ok,pc,r.live,GroupBoot.load o ok copy,same,⟨v,k,o,?_⟩⟩⟩
    · have step : Local P v z (branchFee (s.pc+778) 1 + GroupBoot.fee D) := jump.join run
      obtain ⟨j,limit,path⟩ := step.run
      have time := step.time
      unfold overhead
      exact ⟨⟨j,by omega,path⟩,by omega,r.live⟩
    · intro i hi
      rw [r.frame _ (GroupBoot.high hi),mem]
  · rw [ite_eq_right ok,ite_eq_right (by decide),o.pc] at dest
    obtain ⟨z,run,clear⟩ := GroupAbort.early l o mem jump.live
      (endPC:=endPC) (by rw [dest];exact Compile.placed_left next)
    have step := jump.join run
    obtain ⟨j,limit,path⟩ := step.run
    have time := step.time
    unfold overhead
    exact ⟨z,⟨⟨j,by omega,path⟩,by omega,step.live⟩,.inr ⟨ok,step.live,v,k,o,clear⟩⟩

theorem execute (h : Input D s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program endPC s.pc)) :
    ∃ μ, Stage P s (pre D P s + overhead D s.pc endPC) (Truncate.uniform D.Draw)
      (Routed D P s endPC) μ := by
  unfold program at site
  obtain ⟨ν,t⟩ := GroupGate.joint h live (Compile.placed_left site)
  have main : Stage P s (pre D P s) (Truncate.uniform D.Draw)
      (fun a v => ∃ k, Outcome D P s a v k) ν := by
    refine ⟨t.segment.weaken (Nat.le_add_right ..),t.uniform,?_⟩
    intro x hx
    have o := t.supported x hx
    exact ⟨⟨_,o⟩,o.time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩
  have right := Compile.placed_right site
  rw [GroupGate.joint_length] at right
  obtain ⟨μ,total⟩ := main.next (after:=Routed D P s endPC)
    (c:=overhead D s.pc endPC) id (fun _ _ h' => choose h.layout h'.choose_spec right)
  rw [PMF.map_id] at total
  exact ⟨μ,total⟩

#print axioms program
#print axioms length
#print axioms choose
#print axioms execute
end CVPRelease.GroupEntry
