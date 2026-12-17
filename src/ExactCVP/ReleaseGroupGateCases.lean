import ExactCVP.ReleaseGroupGateBoundary

/-! # Zero matches, repeated signed occurrences, and saturation at K = Q -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)


variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s y z : State} {i k w : ℕ}

/-- Equality for emission is strict failure for the fixed charge, since
the first list is nonempty. All the emitted words remain available. -/
theorem Outcome.saturated (o : Outcome D P s a z k) (pos : 0 < D.u) (eq : D.K a = D.Q) :
    z.mem 254 = 1 ∧ z.mem 255 = 1 ∧ z.mem 214 = (D.Q : ℤ) ∧
    Pilot.R.Check.readPairs z.mem D.base D.Q =
      (FlexBucket.stable a D.xs).map Pilot.R.Check.positions ∧
    ∃ t i j, k = i+j ∧ D.Paid P s a t i ∧ t.mem 215 = 1 ∧
      BudgetGate.AccessBelow P t j 257 ∧ run P j t = PMF.pure z := by
  have fail : ¬D.Pass a := by unfold Data.Pass Data.total; omega
  have emittedEq : D.e a = D.Q := (ite_eq_left eq.le).trans eq
  obtain ⟨t,i,j,steps,d,x⟩ := o.via
  have cuts := x.rejected fail
  have head := d.output.result.equality eq
  refine ⟨o.output.emit.trans (ite_eq_left eq.le),o.output.reject.trans (ite_eq_right fail),
    cuts.2.2.2.2.2.2.2.1.trans head.1,?_,t,i,j,steps,d,head.2.1,cuts.2.2.2.1,x.result⟩
  have ps : List.ofFn (D.ids a) = FlexBucket.stable a D.xs :=
    (FlexBucket.pairedIDs_list ..).trans (ite_eq_left eq.le)
  have ids : Pilot.R.Check.readPairs z.mem D.base (D.e a) =
      (List.ofFn (D.ids a)).map Pilot.R.Check.positions := read_pairs o.frame.ids
  rwa [emittedEq,ps] at ids

namespace Test

def two := emptyDim 2 0
def missed : two.Draw := (0,fun _ => 1)
def collided : two.Draw := (0,0)

theorem short : two.Q = 512 := cap_zero two
theorem miss_count : two.K missed = 0 := by decide
theorem hit_count : two.K collided = 4 := all_pairs (u := 2) (0 : Coeff 0) (r := BucketDraw.k two.u) 0

theorem two_pass {a : two.Draw} (small : two.K a ≤ 4) : two.Pass a := by
  change 2 + 0 + two.K a ≤ two.Q
  rw [short]
  omega

theorem two_end (a : two.Draw) (ok : two.Pass a) :
    (two.plan a).next = 276 + 8*two.K a := by
  rw [Data.plan,GroupBuild.plan_end,GroupBuild.space]
  change two.base + 2*two.e a + (two.e a*(2*0+2*0+6)+0+0*0) = _
  rw [two.size a ok,show two.base = 276 by decide]
  omega

/-- Both offsets appear in one law. The first has no pairs and no groups.
The second has four ordered occurrences of identical rows and one group.
The free word can coincide with the first ID word on the empty branch. -/
theorem zero_and_repeated (s : State) :
    ∃ μ, Joint two host (start two s) μ ∧
      (∃ x ∈ μ.support, x.value = missed ∧ x.state.mem 255 = 0 ∧ x.state.mem 221 = 0 ∧
        x.state.mem 22 = 0 ∧ x.state.mem 249 = 276 ∧ readRaw 0 x.state.mem = [] ∧
        two.Built missed x.state.mem) ∧
      (∃ x ∈ μ.support, x.value = collided ∧ x.state.mem 255 = 0 ∧ x.state.mem 221 = 4 ∧
        x.state.mem 22 = 1 ∧ x.state.mem 249 = 308 ∧
        readIDs x.state.mem = [(0,0),(0,1),(1,0),(1,1)] ∧
        two.Built collided x.state.mem) := by
  have h : Input two (start two s).mem := empty_input s (by decide) 0
  obtain ⟨μ,c⟩ := joint h rfl embedded
  obtain ⟨x,hx,xe,d⟩ := c.realize missed
  obtain ⟨y,hy,ye,e⟩ := c.realize collided
  have yes := two_pass (a := missed) (by rw [miss_count]; decide)
  have ok := two_pass hit_count.le
  have a := d.output.built yes
  have b := e.output.built ok
  have nil : hashPairs missed two.xs = [] := List.length_eq_zero_iff.mp miss_count
  have one : (chosen (hashPairs collided two.xs)).length = 1 := by decide
  refine ⟨μ,c,⟨x,hx,xe,d.output.decision.1.mpr yes,?_,?_,?_,(d.output.raw yes).trans nil,a⟩,
    y,hy,ye,e.output.decision.1.mpr ok,?_,?_,?_,?_,b⟩
  · exact (d.output.input yes).ports.count.trans (congrArg Nat.cast ((two.size _ yes).trans miss_count))
  · rw [(d.output.handoff yes).count,nil]; rfl
  · rw [a.next,two_end _ yes,miss_count]; rfl
  · exact (e.output.input ok).ports.count.trans (congrArg Nat.cast ((two.size _ ok).trans hit_count))
  · rw [(e.output.handoff ok).count,one]; rfl
  · rw [b.next,two_end _ ok,hit_count]; rfl
  · rw [e.output.read,ite_eq_left ok]; decide

/-- A saturated stream of 32 squared ordered matches at rank one. -/
def full : Data 0 1 :=
  ⟨CVP.Parameters.paper,⟨0,0,0⟩,List.replicate 32 0,[],0,258,258,258,258,258,258,290⟩

theorem full_count : full.K (zeroDraw full) = full.Q := by
  have len : full.K (zeroDraw full) = 32*32 :=
    all_pairs (u := 32) (0 : Coeff 1) (r := BucketDraw.k full.u) 0
  rw [len]
  decide

theorem saturated (h : Input full s.mem) (live : s.halted = false)
    (place : At P s.pc (jointProgram s.pc)) :
    ∃ μ, Joint full P s μ ∧ ∃ x ∈ μ.support, x.value = zeroDraw full ∧
      x.state.mem 254 = 1 ∧ x.state.mem 255 = 1 ∧ x.state.mem 214 = 1024 := by
  obtain ⟨μ,c⟩ := joint h live place
  obtain ⟨x,hx,eq,d⟩ := c.realize (zeroDraw full)
  obtain ⟨yes,no,cnt,_⟩ := d.saturated h.layout.pos full_count
  exact ⟨μ,c,x,hx,eq,yes,no,cnt.trans (by decide)⟩

/-- Zero the 32 source words only. The shift is a read-only alias
of the first row, and word 290 starts arbitrary free memory. -/
noncomputable def fullStart (s : State) : State :=
  start full {s with mem := s.mem.filter fun i => i < 258 ∨ 290 ≤ i}

theorem full_input (s : State) : Input full (fullStart s).mem := by
  let mem := s.mem.filter fun i => i < 258 ∨ 290 ≤ i
  obtain ⟨e,p⟩ := installed full mem
  have l : Layout full := by
    refine ⟨by decide,by decide,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide
  have zero (i : ℕ) (lo : 258 ≤ i) (hi : i < 290) : (fullStart s).mem i = 0 := by
    change install full mem i = 0
    rw [install_high _ _ _ (by omega)]
    simp only [mem,Finsupp.filter_apply,ite_eq_right (by omega : ¬ (i < 258 ∨ 290 ≤ i))]
  refine ⟨l,⟨p,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,
    fun i => Fin.elim0 i,?_⟩,e⟩
  · intro i j
    have hi : i.val < 32 := i.isLt
    change (fullStart s).mem (258+i.val*1+j.val) = _
    rw [zero _ (by omega) (by omega)]
    rw [List.get_eq_getElem]
    exact (congrFun (List.getElem_replicate (a := (0 : Coeff 1)) (n := 32) (i := i.val)
      (h := i.isLt)) j).symm
  · intro j
    exact zero (258+j.val) (by omega) (by omega)

theorem saturated_dirty (s : State) :
    ∃ μ, Joint full host (fullStart s) μ ∧ ∃ x ∈ μ.support, x.value = zeroDraw full ∧
      x.state.mem 254 = 1 ∧ x.state.mem 255 = 1 ∧ x.state.mem 214 = 1024 :=
  saturated (full_input s) rfl embedded

end Test

#print axioms Outcome.saturated
#print axioms Test.short
#print axioms Test.miss_count
#print axioms Test.hit_count
#print axioms Test.two_pass
#print axioms Test.two_end
#print axioms Test.full_count
#print axioms Test.full_input
#print axioms Test.saturated
#print axioms Test.zero_and_repeated
#print axioms Test.saturated_dirty

end CVPRelease.GroupGate
