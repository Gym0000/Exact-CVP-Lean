import ExactCVP.ReleaseGroupGatePrefix

/-! # An optional request for a single chronological slice

BucketJoint uses 209 for its left key buffer. The group builder retains
209 but supplies no slice index there. A later caller can park its index
in 132 before the joint call. The five instructions here transfer it and
save the count, the other-list result base, the work row and the frontier
before extraction borrows registers. These instructions are separate
from the main guard, which requires no index.
-/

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
open RSA.Machine.Primitives

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {j w : ℕ}

def requestOps : Ops :=
  [.add r[209] r[132] r[255], .add r[133] r[22] r[255],
   .add r[134] r[219] r[255], .add r[135] r[215] r[255],
   .add r[136] r[249] r[255]]

def requestRegs : Finset ℕ := {209,133,134,135,136}
def sliceText : Text := .seq (block requestOps) GroupBuild.takeText
def sliceProgram (pc : ℕ) := fragment ctl (lowered sliceText) pc

theorem slice_size : (lowered sliceText).size = 113 := rfl
theorem slice_clean : coinFree (lowered sliceText) = true := rfl

abbrev Data.sliceWindow (D : Data m n) (a : D.Draw) (w : ℕ) :=
  GroupBuild.sliceWindow (D.src a) D.u (D.e a) D.v m n w

theorem keep_order {src dst tab stop out r b : ℕ} {f : Fin r → ℕ}
    (hs : 256 < src) (hd : 256 < dst) (ht : 256 < tab) (he : 256 < stop) (ho : 256 < out)
    (o : GroupOrder.Result src dst tab stop out b f s) (fr : SameOutside requestRegs s z) :
    GroupOrder.Result src dst tab stop out b f z := by
  have high (i : ℕ) (h : 256 < i) := fr i (by simp [requestRegs]; omega)
  have old := o.slots.sorted
  have p := old.saved.args
  have pos := o.slots.result.pos
  have sort : Radix.SortedIDs src dst b f (List.finRange r) z := by
    refine ⟨⟨⟨(fr _ (by decide)).trans p.source,(fr _ (by decide)).trans p.dest,
      (fr _ (by decide)).trans p.rows,(fr _ (by decide)).trans p.place⟩,
      fun i => (high _ (by omega)).trans (old.saved.keys i)⟩,
      (fr _ (by decide)).trans old.done,?_,old.perm,old.ordered,old.stable⟩
    exact fun i => (high _ (by omega)).trans (old.output i)
  have saved : GroupOrder.Resident src dst tab stop out b f z :=
    ⟨sort,(fr _ (by decide)).trans o.slots.result.saved.table,
      fun i => (high _ (by omega)).trans (o.slots.stored i),
      (fr _ (by decide)).trans o.scratch,(fr _ (by decide)).trans o.dest⟩
  refine ⟨saved.slots ⟨(fr _ (by decide)).trans pos.idx,(fr _ (by decide)).trans pos.rem,
    (fr _ (by decide)).trans pos.unit⟩ ((fr _ (by decide)).trans o.slots.result.ctrl),
    saved.scratch,saved.dest,fun i => (high _ (by omega)).trans (o.ends i),
    (fr _ (by decide)).trans o.buffer.count,?_⟩
  intro i hi
  exact ⟨(high _ (by omega)).trans (o.buffer.pairs i hi).1,
    (high _ (by omega)).trans (o.buffer.pairs i hi).2⟩

theorem keep_built (l : Layout D) (h : D.Built a s) (fr : SameOutside requestRegs s z) :
    D.Built a z := by
  have k : GroupBuild.KeepsRows (D.plan a) requestRegs := by
    constructor <;> intro i lo hi <;> simp [requestRegs] <;> omega
  have ord := GroupBuild.order_layout (l.space a) (GroupBuild.local_room _ _ _ _ _ _ 0)
  exact ⟨h.toRows.keep (l.space a) k fr,
    keep_order ord.base.table.high ord.base.buffers.work.high ord.space.high ord.scratch.high
      ord.dest.high h.order fr, (fr _ (by decide)).trans h.next⟩

structure Parked (D : Data m n) (a : D.Draw) (s : Memory) : Prop where
  count : s 133 = (D.groups a : ℤ)
  other : s 134 = ((D.plan a).right.out : ℤ)
  work : s 135 = ((D.plan a).right.work : ℤ)
  frontier : s 136 = ((D.plan a).next : ℤ)

theorem request_exact (l : Layout D) (o : Output D a s) (ok : D.Pass a)
    (idx : s 132 = (j : ℤ)) (hj : j < D.groups a) (w : ℕ) :
    ∃ y, ExactRun (D.sliceWindow a w) (block requestOps) s y 5 requestRegs ∧
      D.Built a y ∧ y 209 = (j : ℤ) ∧ Parked D a y := by
  have b := o.built ok
  have bit := o.decision.1.mpr ok
  have room : (D.plan a).next ≤ (D.sliceWindow a w).hi :=
    (GroupBuild.slice_room ..).endpt
  have start := (l.space a).start
  have lim : D.groups a ≤ D.e a := GroupBuild.groups_le ..
  have out := b.other.input.args.out
  have work := b.other.input.args.work
  have high : 256 < (D.sliceWindow a w).hi := by
    rw [Data.plan,GroupBuild.plan_end] at room
    omega
  have count : s 22 = (D.groups a : ℤ) := b.words.1
  have zero : bits 0 ≤ ((D.sliceWindow a w).env 0).width := Nat.zero_le _
  have safe : safeBlock (D.sliceWindow a w) requestOps s := by
    simp [requestOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,
      memoryAddresses,Finsupp.update_apply,idx,bit,count,out,work,b.next,zero]
    have small : D.e a ≤ (D.src a).d := (l.space a).sizes.2.2
    simp only [Data.plan,GroupBuild.plan] at room ⊢
    have countWidth : addressBits (D.groups a) ≤ ((D.sliceWindow a w).env 0).width :=
      address_word (i := D.groups a) (by omega)
    repeat' apply And.intro
    all_goals first | apply address_word; omega | omega
  have wr : writesIn requestRegs requestOps s := by
    simp [requestOps,writesIn,Named.Op.lower,writeAddress,requestRegs]
  have x := ExactRun.ofBlock requestOps safe wr
  refine ⟨_,x,keep_built l b x.frame,?_,⟨?_,?_,?_,?_⟩⟩ <;>
    simp [requestOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,idx,bit,
      count,out,work,b.next]

#print axioms requestOps
#print axioms sliceText
#print axioms sliceProgram
#print axioms slice_size
#print axioms slice_clean
#print axioms keep_built
#print axioms keep_order
#print axioms request_exact

end CVPRelease.GroupGate
