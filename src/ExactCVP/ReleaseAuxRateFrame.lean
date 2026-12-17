import ExactCVP.ReleaseAuxRateBounds

/-! # One actual emit frame on its entire finite support -/

namespace CVPRelease.AuxRate

open CVP
open Spec (Basis Coeff)
open GramCore (Data Column)
open GramRebase (cache)
open AuxChart (rank)
open AuxFinish (Problem)
open ForestArgs (emitArgs)
open ForestLoop (Batch)

/-- Values at the entry of the shared reverse conversion. The child list
can be empty. The pricing theorem does not require the data to be a
correct representation of the forest or the scoring problem. -/
structure Frame where
  m : ℕ
  n : ℕ
  l : ℕ
  i : ℕ
  f : ℕ
  pc : ℕ
  X : Data m (rank l)
  y : Column m
  z : ℤ
  A : Basis m (rank l)
  t : Fin m → ℚ
  Q : ℚ
  xs : List (Coeff (rank l - (Projector.step A Q n).cut.val))
  D : Problem m (rank l)

namespace Frame
variable (a : Frame)

def k := (Projector.step a.A a.Q a.n).cut.val
theorem hk : a.k ≤ rank a.l := Nat.le_of_lt_succ (Projector.step a.A a.Q a.n).cut.isLt

def cacheBits := CacheLeaf.rowBits (cache a.z a.X a.y) a.hk
def next := AuxRows.next (rank a.l) a.k a.f
def args := emitArgs a.n a.l a.i (a.next+8)
def batch := Batch.fromArgs a.args
def step := ForestSwitch.step a.args a.A a.t a.Q a.xs

noncomputable def raw := AuxWalk.raw a.args a.A a.t a.Q a.xs
noncomputable def width := AuxWalk.width a.args a.A a.t a.Q a.xs a.D

def chart := AuxChart.cost a.X a.y a.z a.hk a.f a.pc
def publish := AuxPublish.cost a.D a.next a.i (a.pc+223) a.xs.length
noncomputable def finish :=
  AuxFinish.completionCost a.batch a.step (a.pc+271+3175) a.m a.width
noncomputable def charge := a.chart + a.publish + a.finish
def growth := a.next + 8 + AuxFinish.growth a.batch a.step - a.f

noncomputable def forest (ports : FreshForest.Ports) (len : ℕ) :=
  ForestSwitch.price a.args a.A a.t a.Q a.xs false ports len (a.pc+271)

theorem split (ports : FreshForest.Ports) (len : ℕ) :
    a.chart + a.publish + AuxWalk.price a.args a.A a.t a.Q a.xs a.D ports len (a.pc+271) =
    a.forest ports len + a.charge := by
  change a.chart + a.publish + (a.forest ports len + a.finish) = _
  rw [← Nat.add_assoc, Nat.add_right_comm, Nat.add_comm _ (a.forest ports len)]
  rfl

theorem rank_eq : a.batch.n = a.l := by
  change 15*0+a.l = a.l
  simp

theorem count_eq : a.batch.count =
    Cover.repetitions a.l (Regime.pad a.n) (6+Regime.logarithm a.n) := rfl

theorem cap_eq : a.batch.cap = 2^(a.l+4*Regime.pad a.n) := ForestArgs.emit_caps.2

theorem slots_eq :
    a.batch.slots = ForestCost.rows a.n (6+Regime.logarithm a.n) a.l := by
  rw [Batch.slots, a.count_eq, a.cap_eq]
  rfl

theorem frontier : a.batch.base + AuxFinish.growth a.batch a.step = a.f + a.growth := by
  have above : a.f ≤ a.next := by rw [next, AuxRows.next_eq]; exact Nat.le_add_right ..
  exact (Nat.add_sub_of_le (above.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).symm

end Frame

/-- All signed cells of every physical raw list, before selection. -/
def Roots (a : Frame) (b : ℕ) : Prop :=
  ∀ rs ∈ a.raw.support, ∀ r ∈ rs, ∀ j, (r j).natAbs.size ≤ b

/-- Only binary sizes enter for variable addresses, counts and step.
The descriptor's numerical score scalars are included in emptyWidth. -/
structure Sizes (a : Frame) (b : ℕ) : Prop where
  positive : 1 ≤ b
  ambient : a.m ≤ b
  original : a.n ≤ b
  rank : a.l ≤ b
  index : a.i ≤ b
  cut : a.k ≤ b
  matrix : a.D.matrix.size ≤ b
  target : a.D.target.size ≤ b
  cache : a.cacheBits ≤ b
  emptyWidth : a.D.width [] ≤ b
  children : a.xs.length.size ≤ b
  code : a.pc.size ≤ b
  roots : Roots a b
  step : a.step.size ≤ b
  count : a.batch.count.size ≤ b
  slots : a.batch.slots.size ≤ b
  cap : a.batch.cap.size ≤ b
  cursor : a.f.size ≤ b

variable {a : Frame} {b : ℕ}

theorem Sizes.columns (h : Sizes a b) : AuxChart.rank a.l ≤ b := a.rank_eq.trans_le h.rank

theorem Sizes.small (h : Sizes a b) : Small a.batch a.step b :=
  ⟨h.columns, base_bits h.columns h.cut h.cursor, h.step, h.count, h.slots⟩

theorem Sizes.width (h : Sizes a b) : a.width ≤ b :=
  (AuxWalk.width_le (x := a.args) (A := a.A) (t := a.t) (Q := a.Q) (xs := a.xs)
    (D := a.D) (W := b) h.roots).trans (max_le h.emptyWidth le_rfl)

theorem Sizes.each (h : Sizes a b) (rs) (mem : rs ∈ a.raw.support) :
    a.D.width rs ≤ a.width ∧ a.D.width rs ≤ b := by
  have le : a.D.width rs ≤ a.width :=
    Finset.le_sup (f := a.D.width) ((AuxWalk.finite ..).mem_toFinset.mpr mem)
  exact ⟨le, le.trans h.width⟩

structure Estimate (a : Frame) (b : ℕ) : Prop where
  width : a.width ≤ b
  chart : a.chart ≤ rows b
  publish : a.publish ≤ publication b
  finish : a.finish ≤ (a.batch.slots+1)*selection b
  charge : a.charge ≤ (a.batch.slots+1)*Unit b
  growth : a.growth ≤ (a.batch.slots+1)*Extra b + a.batch.count*a.step
  frontier : a.batch.base + AuxFinish.growth a.batch a.step ≤
    a.f + ((a.batch.slots+1)*Extra b + a.batch.count*a.step)

theorem estimate (h : Sizes a b) : Estimate a b := by
  have c : a.chart ≤ rows b := chart_le h.columns h.cut h.cache h.cursor h.code
  have p : a.publish ≤ publication b :=
    publish_le h.ambient h.columns h.index h.matrix h.target h.emptyWidth
      (show LinftySVP.Algorithm.bits (a.xs.length:ℤ) ≤ b from h.children)
      (next_bits h.columns h.cut h.cursor) (by rw [Nat.add_assoc]; exact offset h.code (by decide))
  have s : a.finish ≤ (a.batch.slots+1)*selection b :=
    finish_le h.small h.ambient h.width (by rw [Nat.add_assoc]; exact offset h.code (by decide))
  have g := end_le (u := a.batch) h.columns h.cut a.f a.step
  refine ⟨h.width, c, p, s, combine c p s, ?_, g⟩
  apply Nat.le_of_add_le_add_left (a := a.f)
  rw [← a.frontier]
  exact g

#print axioms Frame.args
#print axioms Frame.step
#print axioms Frame.growth
#print axioms Frame.split
#print axioms Sizes.each
#print axioms estimate
end CVPRelease.AuxRate
