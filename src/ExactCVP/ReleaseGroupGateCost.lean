import ExactCVP.ReleaseGroupGateData

/-! # Operand and address bounds independent of the draw

The rejected path is metered in a window ending at 257. The (possibly
large) copied base and full count are operands, never effective addresses
on that path. No part of the window is an initialization requirement.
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

namespace Data

variable {m n : ℕ} (D : Data m n)

/-- A numerical majorant for the join frontier and the untruncated count. -/
def capacity := (BucketJoint.window D.u n D.p D.Q 0).hi

def scale := 64*(n + D.u.size + (D.p.size + D.Q.size + 1) + 1) + D.v.size

def wordWidth (w : ℕ) := 3*D.scale + n + 3*(w+2) + 10

def window (a : D.Draw) (w : ℕ) : Window :=
  ⟨258, if D.Pass a then GroupBuild.top (D.src a) (D.e a) D.v m n else 257,
    D.wordWidth w, by decide⟩

/-- Includes the comparison's branch, exit transfers, and every setup instruction. -/
def ticks (a : D.Draw) := 12 + (if D.Pass a then
    1 + (15 + GroupBuild.ticks (D.e a) D.v m n) else 4)

def factor := D.Q + D.u + D.v + 1
def fuel := D.factor * (28 + GroupBuild.rate m n)
def addrWidth (L : ℕ) := 2*(D.scale + L.size) + 5
def price (w L : ℕ) :=
  1 + 3*D.addrWidth L + (D.wordWidth w + D.addrWidth L + 3)^2

def charge (w L : ℕ) := D.factor * ((28 + GroupBuild.rate m n) * D.price w L)

theorem ticks_le (a : D.Draw) : D.ticks a ≤ D.fuel := by
  have e : D.e a ≤ D.Q := (BucketJoint.emitted_bound a).trans (min_le_right ..)
  have b := (GroupBuild.ticks_le (D.e a) D.v m n).trans
    (Nat.mul_le_mul_right _ (show D.e a + D.v + 1 ≤ D.factor by unfold factor; omega))
  have f : 1 ≤ D.factor := Nat.succ_pos _
  rw [ticks, fuel, Nat.mul_add]
  split <;> omega

end Data

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {w L : ℕ}

namespace Layout

variable (l : Layout D)
include l

theorem allowance : 512 + D.base + 2*(D.u*D.u) + D.Q + n ≤ D.capacity := by
  rw [← Nat.mul_assoc]
  exact (FlexBucket.request D.p D.Q ((0,0) : D.Draw) D.xs).address_fit ⟨l.pos,rfl⟩

omit l in
theorem capacity_size : D.capacity.size + D.v.size ≤ D.scale := by
  have : D.capacity.size ≤ 64*(n + D.u.size + (D.p.size + D.Q.size + 1) + 1) :=
    Pilot.Width.width ..
  exact Nat.add_le_add_right this _

theorem majorant (a : D.Draw) :
    D.u ≤ D.capacity ∧ D.K a ≤ D.capacity ∧ D.e a ≤ D.capacity ∧
    (D.src a).d ≤ D.capacity ∧ D.Q ≤ D.capacity ∧ D.base ≤ D.capacity := by
  have := l.allowance
  have := Nat.le_mul_of_pos_left D.u l.pos
  have k : D.K a ≤ D.u*D.u := FlexBucket.count_bound ..
  have e : D.e a ≤ D.u*D.u := (BucketJoint.emitted_bound a).trans (min_le_left ..)
  change _ ∧ _ ∧ _ ∧ D.base + 2*D.e a ≤ _ ∧ _
  omega

theorem bank (a : D.Draw) (w : ℕ) : 256 < (D.window a w).hi := by
  have := (l.space a).start
  simp only [Data.window,GroupBuild.top,GroupBuild.plan_end]
  split <;> omega

theorem build_room (ok : D.Pass a) (w : ℕ) :
    GroupBuild.Room (D.window a w) (D.src a) D.u (D.e a) D.v m n w := by
  constructor
  · simp [Data.window,ok]
  · have u := Nat.size_le_size (l.majorant a).1
    have e := Nat.size_le_size (l.majorant a).2.2.1
    have := capacity_size (D := D)
    rw [GroupBuild.width_eq]
    change _ ≤ D.wordWidth w
    unfold Data.wordWidth
    omega

omit l in
theorem word {x : ℕ} (small : x ≤ D.capacity) :
    BudgetGate.Word (D.window a w) x := by
  apply data_word
  change x.size ≤ D.wordWidth w
  have := Nat.size_le_size small
  have := capacity_size (D := D)
  unfold Data.wordWidth
  omega

theorem total (a : D.Draw) (w : ℕ) :
    BudgetGate.Word (D.window a w) (D.total a) := by
  apply data_word
  change (D.total a).size ≤ D.wordWidth w
  have wide : D.scale+2 ≤ D.wordWidth w := by unfold Data.wordWidth; omega
  apply le_trans _ wide
  apply Nat.size_le.mpr
  have h := capacity_size (D := D)
  have cap : D.capacity < 2^D.scale := Nat.size_le.mp (by omega)
  have v : D.v < 2^D.scale := Nat.size_le.mp (by omega)
  have u := (l.majorant a).1
  have k := (l.majorant a).2.1
  rw [pow_add,Data.total]
  omega

theorem address (a : D.Draw) (w L : ℕ) :
    (max (D.window a w).hi L).size ≤ D.addrWidth L := by
  have b := l.space a
  have hi : (D.window a w).hi ≤
      max ((D.plan a).next + GroupBuild.sliceSpace (D.e a) m) D.v := by
    have := b.start
    change (if D.Pass a then max (D.plan a).next D.v else 257) ≤ _
    rw [Data.plan,GroupBuild.plan_end]
    split <;> omega
  have size := GroupBuild.address_width b hi L
  rw [GroupBuild.inputBits,GroupSlice.magnitudeBits_eq] at size
  apply size.trans
  have u := (l.majorant a).1
  have d := (l.majorant a).2.2.2.1
  have h := capacity_size (D := D)
  have le : (GroupBuild.ceiling (D.src a) D.u D.v L).size ≤ D.scale + L.size := by
    unfold GroupBuild.ceiling
    apply Nat.size_le.mpr
    have c : D.capacity < 2^(D.scale+L.size) := Nat.size_le.mp (by omega)
    have v : D.v < 2^(D.scale+L.size) := Nat.size_le.mp (by omega)
    have j : L < 2^(D.scale+L.size) := Nat.size_le.mp (by omega)
    omega
  unfold Data.addrWidth
  omega

theorem unit_le (a : D.Draw) (w L : ℕ) :
    (D.window a w).unit L ≤ D.price w L := by
  have h := l.address a w L
  rw [MatVec.price_eq, Data.price]
  change 1 + 3*(max (D.window a w).hi L).size +
    (D.wordWidth w + (max (D.window a w).hi L).size + 2 + 1)^2 ≤ _
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem time_le {k : ℕ} (bound : k ≤ D.ticks a) :
    (D.window a w).unit L * k ≤ D.charge w L := by
  rw [Data.charge, ← Nat.mul_assoc, Nat.mul_comm]
  exact Nat.mul_le_mul (bound.trans (D.ticks_le a)) (l.unit_le ..)

end Layout

#print axioms Data.window
#print axioms Data.ticks_le
#print axioms Layout.allowance
#print axioms Layout.capacity_size
#print axioms Layout.majorant
#print axioms Layout.bank
#print axioms Layout.build_room
#print axioms Layout.word
#print axioms Layout.total
#print axioms Layout.unit_le
#print axioms Layout.address
#print axioms Layout.time_le

end CVPRelease.GroupGate
