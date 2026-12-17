import ExactCVP.ReleaseGroupGateDense

/-! # The stopped law of the whole 770-instruction fragment -/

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

namespace Data

variable (D : Data m n)

def jointFuel := BucketJoint.fuel D.u n D.Q + D.fuel
def joinRate := 260*(n+1)*(D.u.size+1)

/-- The two signed widths in the price are computed from the same entry. -/
def polynomial (s : Memory) (L : ℕ) :=
  D.joinRate * BucketJoint.price D.u n D.p D.Q (ParityRows.magnitudeWidth D.xs.get) L +
    (28 + GroupBuild.rate m n) * D.price (D.width s) L

def jointCharge (s : Memory) (L : ℕ) := D.factor * D.polynomial s L

theorem fuel_bound : D.jointFuel ≤ D.factor * (D.joinRate + (28 + GroupBuild.rate m n)) := by
  rw [jointFuel,fuel,Nat.mul_add _ D.joinRate]
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (show D.u + D.Q + 1 ≤ D.factor by unfold factor; omega)

theorem charge_bound (s : Memory) (L : ℕ) :
    BucketJoint.charge D.p D.Q L D.xs D.Q + D.charge (D.width s) L ≤ D.jointCharge s L := by
  rw [jointCharge,polynomial,Nat.mul_add,← Nat.mul_assoc]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul_right _ (show D.u + D.Q + 1 ≤ D.factor by unfold factor; omega)

end Data

/-- The worker's exit and the exact suffix execution witness one physical
return, with the count and clock of that particular draw. -/
structure Outcome (D : Data m n) (P : Program) (s : State) (a : D.Draw)
    (z : State) (k : ℕ) : Prop where
  via : ∃ y i j, k = i+j ∧ D.Paid P s a y i ∧ Execution D a (D.width s.mem) P y z j
  physical : z ∈ (run P k s).support
  pc : z.pc = s.pc+770
  live : z.halted = false
  bound : k ≤ D.jointFuel
  time : z.time ≤ s.time + D.jointCharge s.mem P.length
  output : Output D a z.mem
  frame : Frame D a s.mem z.mem

theorem outcome (h : Input D s.mem) (d : D.Paid P s a y i)
    (x : Execution D a (D.width s.mem) P y z k) : Outcome D P s a z (i+k) := by
  refine ⟨⟨y,i,k,rfl,d,x⟩,?_,?_,x.live,Nat.add_le_add d.uniform_bounds.1 x.bound,
    ?_,x.output,frame h d (preserve h.layout x.path.exactRun.frame)⟩
  · rw [LinftySVP.Algorithm.run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨y,d.physical,by rw [x.result]; simp⟩
  · rw [x.pc,d.pc]
  · exact x.paid.trans ((Nat.add_le_add_right d.uniform_bounds.2 _).trans
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (D.charge_bound ..) _))

/-- The intermediate joint law is retained at the actual return, for
clients needing either the old descriptor bank or the exact first clock. -/
structure Chain (D : Data m n) (P : Program) (s : State)
    (start mid finish : D.Draw → State) (duration extra : D.Draw → ℕ) : Prop where
  input : Input D s.mem
  worker : BucketJoint.Path P s D.rows D.p D.Q D.xs start mid duration
  suffix : ∀ a, Execution D a (D.width s.mem) P (mid a) (finish a) (extra a)

theorem chain (h : Input D s.mem) (live : s.halted = false)
    (place : At P s.pc (jointProgram s.pc)) :
    ∃ start mid finish duration extra, Chain D P s start mid finish duration extra := by
  obtain ⟨worker,tail⟩ := split place
  obtain ⟨start,mid,duration,r⟩ := BucketJoint.path h.bucket live worker
  have go (a : D.Draw) :
      ∃ z k, Execution D a (D.width s.mem) P (mid a) z k := by
    have d := r.paid a
    have atCode : At P (mid a).pc (program (mid a).pc) := by rw [d.pc]; exact tail
    exact placed h.layout (entry_of_paid h d) h.resident.bounds d.live atCode
  choose finish extra proof using go
  exact ⟨start,mid,finish,duration,extra,h,r,proof⟩

def elapsed {u n : ℕ} (duration extra : BucketDraw.Sample u n → ℕ)
    (a : BucketDraw.Sample u n) := BucketJoint.total duration a + extra a

variable {start mid finish : D.Draw → State} {duration extra : D.Draw → ℕ}

namespace Chain

variable (c : Chain D P s start mid finish duration extra)
include c

theorem result (a : D.Draw) : Outcome D P s a (finish a) (elapsed duration extra a) :=
  outcome c.input (c.worker.paid a) (c.suffix a)

theorem resume (N : ℕ) (enough : D.jointFuel ≤ N) :
    run P N s = (Truncate.uniform D.Draw).bind
      fun a => run P (N-elapsed duration extra a) (finish a) := by
  rw [c.worker.resume N ((Nat.le_add_right ..).trans enough)]
  apply Flow.bind_on
  intro a _
  have full := (c.result a).bound.trans enough
  have eq : N - BucketJoint.total duration a =
      extra a + (N-elapsed duration extra a) := by unfold elapsed at *; omega
  rw [eq,LinftySVP.Algorithm.run_add,(c.suffix a).result,PMF.pure_bind]

theorem segment : Flow.Segment P s D.jointFuel
    (BucketJoint.exits finish (elapsed duration extra)) := by
  constructor
  · intro x hx
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact (c.result a).bound
  · intro x hx
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact (c.result a).physical
  · intro N hn
    rw [BucketJoint.exits,PMF.bind_map]
    exact c.resume N hn

end Chain

structure Joint (D : Data m n) (P : Program) (s : State)
    (μ : PMF (Flow.Exit D.Draw)) : Prop where
  segment : Flow.Segment P s D.jointFuel μ
  uniform : μ.map Flow.Exit.value = Truncate.uniform D.Draw
  supported : ∀ x ∈ μ.support, Outcome D P s x.value x.state x.ticks
  coupled : ∃ start mid finish duration extra, Chain D P s start mid finish duration extra ∧
    BucketJoint.Joint P s D.rows D.p D.Q D.xs (BucketJoint.exits mid (BucketJoint.total duration)) ∧
    μ = BucketJoint.exits finish (elapsed duration extra)

theorem Chain.joint (c : Chain D P s start mid finish duration extra) :
    Joint D P s (BucketJoint.exits finish (elapsed duration extra)) := by
  refine ⟨c.segment,?_,?_,start,mid,finish,duration,extra,c,c.worker.joint,rfl⟩
  · rw [BucketJoint.exits,PMF.map_comp]
    exact PMF.map_id _
  · intro x hx
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact c.result a

theorem joint (h : Input D s.mem) (live : s.halted = false)
    (place : At P s.pc (jointProgram s.pc)) : ∃ μ, Joint D P s μ := by
  obtain ⟨_,_,_,_,_,c⟩ := chain h live place
  exact ⟨_,c.joint⟩

#print axioms Data.fuel_bound
#print axioms Data.charge_bound
#print axioms outcome
#print axioms chain
#print axioms Chain.result
#print axioms Chain.joint
#print axioms Chain.resume
#print axioms Chain.segment
#print axioms joint

end CVPRelease.GroupGate
