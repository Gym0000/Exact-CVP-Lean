import ExactCVP.ReleaseWindowStepScale

/-! # Input, addressing, and one common charge window -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- Five scalar arguments. The integral scale is already in the cache. -/
structure Input (a h : ℕ) (C : Cache n) (p : Fraction) (u : Memory) : Prop where
  rank : u 205 = (n : ℤ)
  base : u 210 = (a : ℤ)
  offset : u 211 = (h : ℤ)
  num : u 212 = p.num
  den : u 213 = p.den
  resident : Materialized a C u

/-- The write sets omit all five arguments and the resident cache. -/
def setupWrites : Finset ℕ := {200,201,202,203,204,208,209,214,215,216}
def searchWrites := setupWrites ∪ PickLoop.writes
def handoffWrites : Finset ℕ := {55,56,57,58,59,60,61,62,63,64,65,66,256}
def writes := searchWrites ∪ handoffWrites

theorem mem_writes {r : ℕ} : r ∈ writes ↔
    (20 ≤ r ∧ r ≤ 28) ∨ (30 ≤ r ∧ r ≤ 37) ∨ (40 ≤ r ∧ r ≤ 66) ∨
    (200 ≤ r ∧ r ≤ 204) ∨ (206 ≤ r ∧ r ≤ 209) ∨ (214 ≤ r ∧ r ≤ 216) ∨ r = 256 := by
  simp only [writes, searchWrites, setupWrites, handoffWrites, Finset.mem_union,
    PickLoop.mem_writes, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem registers : ∀ r ∈ writes, r ≤ 256 := by
  intro r hr
  rw [mem_writes] at hr
  omega

theorem setup_sub : setupWrites ⊆ searchWrites := Finset.subset_union_left
theorem loop_sub : PickLoop.writes ⊆ searchWrites := Finset.subset_union_right
theorem search_sub : searchWrites ⊆ writes := Finset.subset_union_left
theorem handoff_sub : handoffWrites ⊆ writes := Finset.subset_union_right

theorem Input.frame (x : Input a h C p u) (high : 257 ≤ a) (f : SameOutside writes u v) :
    Input a h C p v := by
  have keep (j : ℕ) (hj : a ≤ j) : v j = u j :=
    f j (fun hit => by have := registers j hit; omega)
  refine ⟨(f _ (by simp [mem_writes])).trans x.rank, (f _ (by simp [mem_writes])).trans x.base,
    (f _ (by simp [mem_writes])).trans x.offset, (f _ (by simp [mem_writes])).trans x.num,
    (f _ (by simp [mem_writes])).trans x.den,
    ⟨fun i j => (keep _ ?_).trans (x.resident.entries i j),
      fun i => (keep _ ?_).trans (x.resident.target i),
      fun i => (keep _ ?_).trans (x.resident.diag i),
      fun i => (keep _ ?_).trans (x.resident.prev i),
      (keep _ ?_).trans x.resident.den, x.resident.positive⟩⟩
  all_goals try simp only [denominator, predecessors, diagonals, CacheRAM.targets]
  all_goals omega

def argument (p : Fraction) (D : ℤ) := scaled (positivePair p) D

/-- Bit lengths used only for the proof. No computed window bound is an input. -/
def allowance (C : Cache n) (h : ℕ) (p : Fraction) :=
  PickScan.uniformBits (pivots C h) (argument p C.denominator) n +
    ScalarBounds.bits p.num.natAbs + ScalarBounds.bits p.den.natAbs +
    ScalarBounds.bits C.denominator.natAbs

def ceiling (a n h : ℕ) :=
  max (a + CacheRAM.cells n) (PickScan.cells (descriptor a n h) (n-h))

def width (H : ℕ) := 36*H+16

def window (a h : ℕ) (C : Cache n) (p : Fraction) : Window :=
  ⟨258, ceiling a n h, width (allowance C h p), Nat.le_refl _⟩

structure Room (W : Window) (a h : ℕ) (C : Cache n) (p : Fraction) (H : ℕ) : Prop where
  top : ceiling a n h ≤ W.hi
  wide : width H ≤ W.width
  size : allowance C h p ≤ H

theorem tight (a h : ℕ) (C : Cache n) (p : Fraction) :
    Room (window a h C p) a h C p (allowance C h p) := ⟨le_rfl, le_rfl, le_rfl⟩

namespace Room
variable (l : Room W a h C p H)
include l

theorem word : 36*H+16 ≤ (W.env 0).width := l.wide.trans (by simp [Window.env]; omega)

theorem raw : bits p.num ≤ H ∧ bits p.den ≤ H ∧ bits C.denominator ≤ H := by
  have t := l.size
  simp only [allowance, ScalarBounds.bits_eq_size] at t
  change p.num.natAbs.size ≤ H ∧ p.den.natAbs.size ≤ H ∧ C.denominator.natAbs.size ≤ H
  omega

theorem uniform : PickScan.uniformBits (pivots C h) (argument p C.denominator) n ≤ H := by
  have := l.size
  unfold allowance at this
  omega

theorem layout : PickScan.Layout W (descriptor a n h) (n-h)
    (PickScan.pairWidth (PickScan.uniformBits (pivots C h) (argument p C.denominator) n)) := by
  refine ⟨(le_max_right ..).trans l.top, ?_⟩
  rw [PickScan.pairWidth_eq]
  have := l.uniform
  exact le_trans (by unfold width; omega) l.wide

theorem pair (hi : i ≤ Pick.count n) :
    PickScan.pairBits (pivots C h) (argument p C.denominator) n i ≤ H :=
  (PickScan.uniform_fit hi).trans l.uniform

theorem pivotBits (j : Fin (n-h)) :
    bits (pivots C h j).num ≤ H ∧ bits (pivots C h j).den ≤ H :=
  (PickScan.fields_le.mp (PickScan.pair_le.mp (l.pair (Nat.zero_le _))).1.1).2 j

theorem cacheTop : denominator a n < W.hi := by
  have le : a + CacheRAM.cells n ≤ W.hi := (le_max_left ..).trans l.top
  rw [← CacheRAM.end_eq] at le
  exact le

end Room

#print axioms argument
#print axioms window
#print axioms writes
#print axioms Input.frame
#print axioms Room.layout

end CVPRelease.WindowStep
