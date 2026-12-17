import ExactCVP.ReleaseGroupGateRequest

/-! # A paid slice continuation from any accepted physical return -/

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

open Twice (selectPairs)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {j w k : ℕ}

abbrev Data.slice (D : Data m n) (a : D.Draw) := (D.plan a).slice (D.e a) m

def sliceWrites (D : Data m n) (a : D.Draw) (k : ℕ) :=
  requestRegs ∪ (D.plan a).takeWrites (D.e a) m k

def sliceTicks (k m : ℕ) := 5 + (7 + GroupSlice.ticks k m)

theorem take_low (l : Layout D) (a : D.Draw) (k : ℕ) {i : ℕ}
    (lo : 120 ≤ i) (hi : i ≤ 136 ∨ 250 ≤ i ∧ i ≤ 255) :
    i ∉ (D.plan a).takeWrites (D.e a) m k := by
  intro hit
  have start := (l.space a).start
  simp only [GroupBuild.Plan.takeWrites,Finset.mem_union,GroupBuild.sliceRegs,Finset.mem_insert,
    Finset.mem_singleton,GroupSlice.mem_writes,GroupSlice.outputs,GroupBuild.Plan.slice,
    GroupSlice.connect,GroupBuild.Plan.dest,Data.plan,GroupBuild.plan,mem_rg] at hit
  omega

structure Extracted (D : Data m n) (a : D.Draw) (j : ℕ) (key : Coeff n)
    (s z : Memory) : Prop extends Parked D a z where
  output : ∃ y, GroupSlice.Output (D.slice a) j (hashPairs a D.xs) key D.C D.xs.get
    D.shift (D.ids a) y z
  otherRows : TableAt z (D.plan a).right.out (OtherRows.values D.C D.ys.get D.shift)
  next : z 249 = (((D.plan a).next + GroupBuild.sliceSpace (D.e a) m : ℕ) : ℤ)
  prior : ∀ i, 256 < i → i < (D.plan a).next → z i = s i
  ports : ∀ i, 120 ≤ i → i ≤ 132 → z i = s i
  header : ∀ i, 250 ≤ i → i ≤ 255 → z i = s i

theorem slice_exact (l : Layout D) (o : Output D a s) (ok : D.Pass a)
    (b : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift)
    (index : s 132 = (j : ℤ)) (hj : j < (chosen (hashPairs a D.xs)).length) :
    let key := (chosen (hashPairs a D.xs))[j]
    let k := (selectPairs (hashPairs a D.xs) key).length
    ∃ z, ExactRun (D.sliceWindow a w) sliceText s z (sliceTicks k m) (sliceWrites D a k) ∧
      Extracted D a j key s z := by
  have raw := D.raw a ok
  have eq := congrArg chosen raw
  have idx : j < D.groups a := by rw [Data.groups,GroupBuild.groups,raw]; exact hj
  obtain ⟨r,pre,old,req,save⟩ := request_exact l o ok index idx w
  obtain ⟨y,z,call,done⟩ := GroupBuild.take_exact (l.space a) (GroupBuild.slice_room ..)
    (le_max_left ..) old b req idx
  let key := (chosen (hashPairs a D.xs))[j]
  let k := (selectPairs (hashPairs a D.xs) key).length
  have keyEq : (chosen (GroupSlice.records D.xs.get (D.ids a)))[j]'idx = key :=
    List.getElem_of_eq eq idx
  have len : GroupBuild.selectedCount D.xs.get (D.ids a) j idx = k := by
    rw [GroupBuild.selectedCount,keyEq,raw]
  rw [len] at call
  have result := done.output
  rw [keyEq,raw] at result
  have keep (i : ℕ) (lo : 120 ≤ i) (hi : i ≤ 136 ∨ 250 ≤ i ∧ i ≤ 255) :=
    call.frame i (take_low l a k lo hi)
  have same (i : ℕ) (h : 120 ≤ i ∧ i ≤ 132 ∨ 250 ≤ i ∧ i ≤ 255) : z i = s i :=
    (keep i (by omega) (by omega)).trans (pre.frame _ (by simp [requestRegs]; omega))
  refine ⟨z, (pre.enlarge Finset.subset_union_left).seq (call.enlarge Finset.subset_union_right),
    ⟨(keep 133 (by decide) (by decide)).trans save.count,
     (keep 134 (by decide) (by decide)).trans save.other,
     (keep 135 (by decide) (by decide)).trans save.work,
     (keep 136 (by decide) (by decide)).trans save.frontier⟩,
    ⟨y,result⟩,done.other,done.next,?_,fun i lo hi => same i (.inl ⟨lo,hi⟩),
    fun i lo hi => same i (.inr ⟨lo,hi⟩)⟩
  intro i hi lt
  exact (done.prior i hi lt).trans (pre.frame _ (by simp [requestRegs]; omega))

theorem slice_run (l : Layout D) (o : Output D a s) (ok : D.Pass a)
    (b : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift)
    (index : s 132 = (j : ℤ)) (hj : j < (chosen (hashPairs a D.xs)).length) :
    let key := (chosen (hashPairs a D.xs))[j]
    let k := (selectPairs (hashPairs a D.xs) key).length
    Runs (D.sliceWindow a w) sliceText s (sliceTicks k m)
      (sliceWrites D a k) (Extracted D a j key s) := by
  obtain ⟨_,x,d⟩ := slice_exact l o ok b index hj
  exact x.runs d

variable {P : Program} {t y : State}

/-- The extra index may be supplied before the random draw. Only the
optional continuation requires it, and only for an occupied group. -/
theorem Outcome.extract (h : Outcome D P t a y k) (input : Input D t.mem)
    (ok : y.mem 255 = 0) (index : t.mem 132 = (j : ℤ))
    (hj : j < (chosen (hashPairs a D.xs)).length)
    (place : At P y.pc (sliceProgram y.pc)) :
    let key := (chosen (hashPairs a D.xs))[j]
    let count := (selectPairs (hashPairs a D.xs) key).length
    let W := D.sliceWindow a (D.width t.mem)
    ∃ v, LabelMaterial.Returned W (y.pc+113) P y v 113 (sliceTicks count m)
      (sliceWrites D a count) ∧ Extracted D a j key y.mem v.mem ∧
      v.time ≤ y.time + (count+1) * (GroupBuild.unitBound n (D.width t.mem)
        (GroupBuild.inputBits (D.src a) D.u D.v (y.pc+113)) * (16*m+73)) := by
  intro key count W
  obtain ⟨z,path,res⟩ := slice_exact input.layout h.output (h.output.decision.1.mp ok)
    input.resident.bounds ((h.frame.saved _ (by decide) (by decide)).trans index) hj
  obtain ⟨v,ret,out⟩ := LabelMaterial.placed (post := Extracted D a j key y.mem)
    path res h.live place (L := y.pc+113) (by rw [slice_size])
  have le : sliceTicks count m ≤ (count+1)*(16*m+73) := by
    have := GroupSlice.ticks_le count m
    rw [sliceTicks,show 16*m+73 = 16*m+61+12 by omega,Nat.mul_add (count+1)]
    omega
  refine ⟨v,ret,out,ret.time.trans (Nat.add_le_add_left ?_ _)⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (GroupBuild.unit_le (input.layout.space a) _ _ le_rfl) le

#print axioms take_low
#print axioms slice_exact
#print axioms slice_run
#print axioms Outcome.extract

end CVPRelease.GroupGate
