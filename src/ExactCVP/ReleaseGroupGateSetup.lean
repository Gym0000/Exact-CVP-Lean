import ExactCVP.ReleaseGroupGateGuard

/-! # Transfer of the exact physical stream into the builder -/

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

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {w : ℕ}

def setupRegs : Finset ℕ := {210,211,212,217,218,220,221,222,223,224,228,247,248,255}

theorem setup_high {i : ℕ} (hi : 256 < i) : i ∉ setupRegs := by
  simp [setupRegs]
  omega

theorem setup_safe (l : Layout D) (p : Ports D s) (d : Guarded D a s)
    (ok : D.Pass a) (w : ℕ) : safeBlock (D.window a w) setupOps s := by
  have q := l.build_room ok w
  have endpt : D.base+2*D.e a ≤ (D.window a w).hi := q.start
  have b := D.past
  have := l.high
  have := l.rows.bound
  have := l.matrix.bound
  have := l.first.bound
  have := l.second.bound
  have := l.other.bound
  have := l.shift.bound
  have hv : D.v ≤ (D.window a w).hi := (le_max_right ..).trans q.high
  have hu : D.u ≤ D.base := by rw [Data.base,BucketJoint.out_eq]; omega
  have zero : bits 0 ≤ ((D.window a w).env 0).width := Nat.zero_le _
  have addr {i : ℕ} (fit : i ≤ (D.window a w).hi) :
      addressBits i ≤ ((D.window a w).env 0).width := address_word fit
  have num : s 252 = (D.e a : ℤ) := by rw [D.size a ok,d.count]
  simp [setupOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,
    memoryAddresses,Finsupp.update_apply,p.num,p.rank,p.matrix,p.other,p.second,
    p.countY,num,p.rows,p.shift,d.base,p.first,p.count,zero]
  simp only [← Nat.cast_add]
  repeat' apply And.intro
  all_goals first | apply address_word; omega | apply addr; omega | omega

theorem setup_ports (p : Ports D s) (d : Guarded D a s) (ok : D.Pass a) :
    GroupBuild.Ports (D.src a) D.u (D.e a) D.v m n (evalBlock setupOps s) := by
  have num : s 252 = (D.e a : ℤ) := by rw [D.size a ok,d.count]
  constructor <;>
    simp [setupOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,p.num,p.rank,
      p.matrix,p.other,p.second,p.countY,num,p.rows,p.shift,d.base,p.first,p.count,
      Data.src,Data.sources,two_mul,add_assoc]

theorem setup_exact (l : Layout D) (e : Entry D a s) (d : Guarded D a s)
    (ok : D.Pass a) (w : ℕ) :
    ∃ y, ExactRun (D.window a w) (block setupOps) s y 15 setupRegs ∧
      D.BuildEntry a y ∧ Guarded D a y ∧ y 255 = 0 := by
  have wr : writesIn setupRegs setupOps s := by
    simp [writesIn,setupOps,Named.Op.lower,writeAddress,setupRegs]
  have x := ExactRun.ofBlock setupOps (setup_safe l e.resident.ports d ok w) wr
  have r := e.resident.keep l (fun j lo hi => x.frame j (by simp [setupRegs]; omega))
    (fun j hi _ => x.frame j (setup_high hi))
  refine ⟨_, x, ⟨setup_ports e.resident.ports d ok,r.matrix,r.first,r.second,r.rows,r.other,
    r.shift,?_⟩,d.keep (fun j lo hi => x.frame j (by simp [setupRegs]; omega)),?_⟩
  · apply (e.ids ok).keep _ x.frame
    exact Finset.disjoint_left.mpr fun _ hj =>
      setup_high ((l.space a).ids.high.trans_le (mem_rg.mp hj).1)
  · simp [setupOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply]

/-- Both the real call boundary and the original source IDs are retained. -/
structure Accepted (D : Data m n) (a : D.Draw) (w : ℕ) (s z : Memory) : Prop where
  pass : D.Pass a
  called : ∃ y k, ExactRun (D.window a w) (block setupOps) s y 15 setupRegs ∧
    D.BuildEntry a y ∧ k ≤ GroupBuild.ticks (D.e a) D.v m n ∧
    ExactRun (D.window a w) GroupBuild.buildText y z k
      (GroupBuild.writes (D.src a) (D.e a) D.v m n (D.groups a)) ∧ D.BuildResult a y z

def buildWrites (D : Data m n) (a : D.Draw) :=
  GroupBuild.writes (D.src a) (D.e a) D.v m n (D.groups a)

theorem free_header (l : Layout D) (a : D.Draw) {j : ℕ} (lo : 250 ≤ j) (hi : j ≤ 255) :
    j ∉ buildWrites D a :=
  (GroupBuild.protect (l.space a) _).low j (by omega) (by unfold GroupBuild.Low; omega)

/-- The successful branch contains the actual bound and path of the
415-instruction builder, starting at the adapter's return memory. -/
theorem accepted_run (l : Layout D) (e : Entry D a s) (d : Guarded D a s)
    (ok : D.Pass a) (b : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift) :
    Runs (D.window a w) acceptedText s (15 + GroupBuild.ticks (D.e a) D.v m n)
      (setupRegs ∪ buildWrites D a)
      (fun z => Guarded D a z ∧ z 255 = 0 ∧ Accepted D a w s z) := by
  obtain ⟨y,setup,args,head,bit⟩ := setup_exact l e d ok w
  obtain ⟨z,k,le,call,out⟩ := GroupBuild.build_path (l.space a) (l.build_room ok w) args b
  have path := (setup.enlarge (Finset.subset_union_left (s₂ := buildWrites D a))).seq
    (call.enlarge Finset.subset_union_right)
  have same (j : ℕ) (lo : 250 ≤ j) (hi : j ≤ 255) :=
    call.frame j (free_header l a lo hi)
  exact ⟨z,_,path.steps,Nat.add_le_add_left le _,
    ⟨head.keep (fun j lo hi => same j lo (by omega)),(same 255 (by decide) le_rfl).trans bit,
     ok,y,k,setup,args,le,call,out⟩,path.frame,path.writes⟩

#print axioms setup_high
#print axioms setup_safe
#print axioms setup_ports
#print axioms free_header
#print axioms setup_exact
#print axioms accepted_run

end CVPRelease.GroupGate
