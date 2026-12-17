import ExactCVP.ReleaseMiddleModel
import ExactCVP.ReleaseSlots
import ExactCVP.SortZero

/-!
# Fixed code and calling convention

The resident columns are indexed by original ID. Registers 202 and 207
agree with the dictionary builder. Registers 208, 209 and 221 point to
the side bits, triples and the two adjacent scratch lanes. Register 22
returns the number of triples. The unit and cursor convention agrees
with the radix and slot scans. Only registers 20 through 32 and the
compiler control cell are volatile. No register holds a hidden argument.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k : ℕ} {m v : Memory} {a : Layout u} {side : Fin u → Bool}

structure Bases where
  home : ℕ
  flags : ℕ
  out : ℕ
  tmp : ℕ

variable {p : Bases}

/-- Four disjoint regions in any order. All ends are exclusive. -/
structure Space (w : Window) (p : Bases) (u : ℕ) : Prop where
  homeHigh : 257 < p.home
  flagsHigh : 257 < p.flags
  outHigh : 257 < p.out
  tmpHigh : 257 < p.tmp
  homeEnd : p.home + u ≤ w.hi
  flagsEnd : p.flags + u ≤ w.hi
  outEnd : p.out + 3*u ≤ w.hi
  tmpEnd : p.tmp + 2*u ≤ w.hi
  sources : apart p.home u p.flags u
  homeOut : apart p.home u p.out (3*u)
  flagsOut : apart p.flags u p.out (3*u)
  homeTmp : apart p.home u p.tmp (2*u)
  flagsTmp : apart p.flags u p.tmp (2*u)
  regions : apart p.out (3*u) p.tmp (2*u)

theorem Space.room (sp : Space w p u) : 256 < w.hi := by
  have := sp.homeHigh
  have := sp.homeEnd
  omega

theorem Space.count (sp : Space w p u) : u ≤ w.hi :=
  (Nat.le_add_left ..).trans sp.homeEnd

structure Extra (p : Bases) (side : Fin u → Bool) (m : Memory) : Prop where
  flags : m 208 = (p.flags : ℤ)
  out : m 209 = (p.out : ℤ)
  tmp : m 221 = (p.tmp : ℤ)
  bits : Pilot.B.KeysAt m p.flags (fun i => (side i).toNat)

structure Input (p : Bases) (a : Layout u) (side : Fin u → Bool) (m : Memory) : Prop
    extends Extra p side m where
  rows : m 202 = (u : ℤ)
  home : m 207 = (p.home : ℤ)
  dictionary : Pilot.B.KeysAt m p.home a.home

/-- The zeroing loop counts down over the whole two-lane region. -/
def startClear : Ops := [.const r[20] 0, .const r[21] 1, .add r[22] r[202] r[202]]

def clearLanes : Text := .seq (block startClear) (.whilePos r[22] (block Pilot.B.sortZeroOps))

def setup : Ops :=
  [.const r[20] 0, .add r[21] r[202] r[20], .const r[23] 1, .const r[22] 0]

def fetch : Ops :=
  [.add r[24] r[207] r[20], .load r[24] r[24],
   .add r[25] r[208] r[20], .load r[25] r[25]]

/-- At exit, 26 points to the arriving lane and 27 to the other lane. -/
def locate : Ops :=
  [.add r[24] r[221] r[24], .mul r[26] r[25] r[202],
   .add r[27] r[24] r[202], .sub r[27] r[27] r[26], .add r[26] r[24] r[26]]

/-- Total division gives zero on the sentinel and one on every stored ID. -/
def probe : Ops :=
  [.load r[28] r[26], .ediv r[28] r[28] r[28], .sub r[28] r[23] r[28]]

/-- Only the first arrival on this side executes these instructions. -/
def claim : Ops :=
  [.const r[28] 0, .add r[24] r[20] r[23], .store r[26] r[24], .load r[29] r[27]]

/-- Decode the partner and place raw left and right IDs in 31 and 32. -/
def orderPair : Ops :=
  [.sub r[29] r[29] r[23], .sub r[30] r[23] r[25],
   .mul r[31] r[20] r[30], .mul r[32] r[29] r[25], .add r[31] r[31] r[32],
   .mul r[32] r[20] r[25], .mul r[30] r[29] r[30], .add r[32] r[32] r[30]]

def reserve : Ops :=
  [.const r[29] 0, .const r[24] 3, .mul r[24] r[22] r[24],
   .add r[24] r[209] r[24], .add r[22] r[22] r[23]]

def storeHit : Ops :=
  [.store r[24] r[20], .add r[24] r[24] r[23], .store r[24] r[31],
   .add r[24] r[24] r[23], .store r[24] r[32]]

def emit : Text := .seq (block orderPair) (.seq (block reserve) (block storeHit))

def first : Text := .seq (block claim) (.whilePos r[29] emit)

def inspect : Text := .seq (block fetch) (.seq (block locate) (block probe))

def visit : Text := .seq inspect (.whilePos r[28] first)

def round : Text := .seq visit (block Radix.nextOps)

def scan : Text := .seq (block setup) (.whilePos r[21] round)

/-- Complete physical pass, including initialization on dirty memory. -/
def middle : Text := .seq clearLanes scan

theorem middle_clean : coinFree (lowered middle) = true := rfl

def regs : Finset ℕ := insert ctl (rg 20 13)

def writes (p : Bases) (u n : ℕ) : Finset ℕ :=
  regs ∪ rg p.tmp (2*u) ∪ rg p.out (3*n)

theorem mem_regs {x : ℕ} : x ∈ regs ↔ x = 256 ∨ (20 ≤ x ∧ x < 33) := by
  simp only [regs, show ctl = 256 from rfl, Finset.mem_insert, mem_rg]

theorem mem_writes {x : ℕ} : x ∈ writes p u n ↔
    x ∈ regs ∨ (p.tmp ≤ x ∧ x < p.tmp+2*u) ∨ (p.out ≤ x ∧ x < p.out+3*n) := by
  simp only [writes, Finset.mem_union, mem_rg, or_assoc]

theorem writes_mono (le : k ≤ n) : writes p u k ⊆ writes p u n := by
  intro x hx
  rw [mem_writes, mem_regs] at hx ⊢
  omega

theorem regs_sub : regs ⊆ writes p u n :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem motion_sub : Radix.motion ⊆ regs := by
  intro x hx
  simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl] at hx
  rw [mem_regs]
  omega

theorem ctrl_mem : ctl ∈ regs := Finset.mem_insert_self ..

theorem Space.protect (sp : Space w p u) (le : n ≤ u) :
    Disjoint (writes p u n) (rg p.home u ∪ rg p.flags u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have := sp.homeHigh
  have := sp.flagsHigh
  have ho := sp.homeOut
  have ht := sp.homeTmp
  have fo := sp.flagsOut
  have ft := sp.flagsTmp
  unfold apart at ho ht fo ft
  rw [mem_writes, mem_regs] at hx
  simp only [Finset.mem_union, mem_rg] at hy
  omega

theorem Input.frame (data : Input p a side m) (sp : Space w p u)
    (fr : SameOutside (writes p u u) m v) : Input p a side v := by
  have := sp.outHigh
  have := sp.tmpHigh
  have keep (x : ℕ) (lo : 200 ≤ x) (hi : x ≤ 255) : v x = m x :=
    fr _ (by rw [mem_writes, mem_regs]; omega)
  have source (x : ℕ) (hx : x ∈ rg p.home u ∪ rg p.flags u) : v x = m x :=
    fr _ (fun hit => Finset.disjoint_left.mp (sp.protect le_rfl) hit hx)
  refine ⟨⟨(keep _ (by decide) (by decide)).trans data.flags,
    (keep _ (by decide) (by decide)).trans data.out,
    (keep _ (by decide) (by decide)).trans data.tmp, ?_⟩,
    (keep _ (by decide) (by decide)).trans data.rows,
    (keep _ (by decide) (by decide)).trans data.home, ?_⟩
  · intro i
    exact (source _ (Finset.mem_union_right _ (mem_rg.mpr ⟨by omega, by omega⟩))).trans
      (data.bits i)
  · intro i
    exact (source _ (Finset.mem_union_left _ (mem_rg.mpr ⟨by omega, by omega⟩))).trans
      (data.dictionary i)

end CVPRelease.Middle
