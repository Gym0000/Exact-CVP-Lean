import ExactCVP.ReleaseRiseLoopLaw

/-! # Inspecting the visits on one supported return -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State run run_add)
open SpineLaw (Table Width)
open CVPRelease.Flow (Exit)
open RSA.RAM.Lib

variable {m n i j k unit : ℕ} {x : Input m n} {P body : Program} {entry s z : State}
  {xs : Table} {e : Exit Table} {hj : j < x.frames.length}

/-- A particular call, with both the prefix ending at its header and the
continuation from its paid back edge to the specified final state. -/
def Occurs (x : Input m n) (P body : Program) (entry : State) (unit : ℕ)
    (i : ℕ) (hi : i+1 < x.frames.length) (z : State) (ticks : ℕ) : Prop :=
  ∃ a child start u e w b,
    Trail x P body entry unit (i+1) hi child start a ∧
    Turn x P body entry unit i hi child start u e w ∧
    ticks = a + (scanTicks x (i+1) + (e.ticks+1)) + b ∧
    z ∈ (run P b w).support

theorem Occurs.extend {hi : i+1 < x.frames.length}
    (o : Occurs x P body entry unit i hi s k) (path : z ∈ (run P j s).support) :
    Occurs x P body entry unit i hi z (k+j) := by
  obtain ⟨a,ys,t,u,y,w,b,tr,turn,eq,tail⟩ := o
  refine ⟨a,ys,t,u,y,w,b+j,tr,turn,by rw [eq,Nat.add_assoc _ b j],?_⟩
  rw [run_add,PMF.mem_support_bind_iff]
  exact ⟨_,tail,path⟩

theorem Trail.visit (tr : Trail x P body entry unit j hj xs s k)
    (le : j ≤ i) (hi : i+1 < x.frames.length) : Occurs x P body entry unit i hi s k := by
  induction tr with
  | first last _ => omega
  | @step j hj child t u z y a prev turn ih =>
    rcases le.eq_or_lt with eq | lt
    · subst i
      exact ⟨a,child,t,u,y,z,0,prev,turn,rfl,(PMF.mem_support_pure_iff ..).mpr rfl⟩
    · exact (ih lt).extend turn.physical

theorem Traversal.visit (tr : Traversal x P body entry unit xs z k)
    (hi : i+1 < x.frames.length) : Occurs x P body entry unit i hi z k := by
  obtain ⟨s,a,prev,last,rfl⟩ := tr
  exact (prev.visit (Nat.zero_le _) hi).extend (by rw [last.run.1,PMF.mem_support_pure_iff])

/-- The number of instructions outside the slot on the i auxiliary visits
nearest the original record. A scan includes the conditional transfer,
the extra instruction is the jump back. -/
noncomputable def overhead (x : Input m n) (i : ℕ) :=
  ∑ j ∈ Finset.range i, (scanTicks x (j+1) + 1)

theorem Trail.fuel (tr : Trail x P body entry unit j hj xs s k) :
    ∃ calls : List ℕ, calls.length + (j+1) = x.frames.length ∧
      (∀ t ∈ calls, t ≤ unit) ∧
      k + overhead x j = 4 + overhead x (x.frames.length-1) + calls.sum := by
  induction tr with
  | @first j hj s last _ =>
    exact ⟨[],by simp [last],by simp,by rw [← last,Nat.add_sub_cancel]; rfl⟩
  | @step j hj child t u z y a prev turn ih =>
    obtain ⟨calls,len,bd,total⟩ := ih
    obtain ⟨_,g,he⟩ := turn.emission
    refine ⟨y.ticks :: calls,by rw [List.length_cons]; omega,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · exact g.segment.bounded y he
      · exact bd r mem
    · have next : overhead x (j+1) = overhead x j + (scanTicks x (j+1)+1) :=
        Finset.sum_range_succ _ _
      rw [next] at total
      rw [List.sum_cons]
      omega

/-- Four boot instructions and 33 for the original, including both jumps.
Every auxiliary visit contributes its actual reader fuel and two jumps. -/
theorem Traversal.fuel (h : Start x entry) (tr : Traversal x P body entry unit xs z k) :
    ∃ calls : List ℕ, calls.length + 1 = (entry.mem 218).toNat ∧
      (∀ t ∈ calls, t ≤ unit) ∧ k = 37 + overhead x calls.length + calls.sum := by
  obtain ⟨s,a,prev,_,rfl⟩ := tr
  obtain ⟨calls,len,bd,total⟩ := prev.fuel
  have count : entry.mem 218 = (x.frames.length : ℤ) := h.output.count
  rw [count,Int.toNat_natCast]
  have zero : overhead x 0 = 0 := by simp [overhead]
  rw [zero,← len,Nat.add_sub_cancel] at total
  exact ⟨calls,len,bd,by omega⟩

/-- Typed view of the actual table consumed by a particular call. -/
theorem Request.typed {hi : i+1 < x.frames.length} (a : Request x P entry unit i hi xs s)
    (h : Start x entry) :
    let g := x.frames[i+1]
    let f := x.frames[i]'(Nat.lt_of_succ_lt hi)
    let child := readRows g.remaining s.mem
    let B := Projector.image x.A g.start
    let y := RationalChart.projectOff x.A g.start x.t
    SpineLaw.erase child = xs ∧
    WordsAt s.mem (base s.mem) (ForestArgs.rowWords child) ∧
    g.cols = f.remaining ∧
    ∃ eq : g.cols - (Projector.step B g.variance n).cut.val = g.remaining,
      x.emit i hi xs = (RecPlan.emit RecPlan.fair B y g.variance (SpineLaw.goalSq f) n
        (6 + Regime.logarithm n) (SpineLaw.reindex eq child)).map SpineLaw.erase := by
  intro g f child B y
  have ctx := h.schedule.ctx hi
  have eq : child = SpineLaw.read g.remaining xs := a.bank.table.readback a.width
  have erase : SpineLaw.erase child = xs := by rw [eq,SpineLaw.erase_read a.width]
  refine ⟨erase,by rw [eq]; exact (a.bank.table.typed a.width).1,
    a.parent.follows.cols,SpineLaw.child_rank ctx,?_⟩
  rw [← erase,Input.emit,SpineLaw.kernel,SpineLaw.recorded_typed RecPlan.fair ctx]
  rfl

#print axioms Traversal.visit
#print axioms Traversal.fuel
#print axioms Request.typed
end CVPRelease.RiseLoop
