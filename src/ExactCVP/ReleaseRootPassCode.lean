import ExactCVP.ReleaseRootPassHistory

/-! Fixed RAM text. The first two lanes hold counts and the last two
hold raw IDs. Only the count lanes are initialized. The burst ABI keeps
202 (the trigger) and 26 (the own count address) live across the call. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

/-- The incoming 202 is copied to 30 before reusing 202 as the scan index. -/
def setup : Ops :=
  [.const r[30] 0, .add r[30] r[202] r[30], .add r[31] r[30] r[30],
   .const r[32] 1, .const r[202] 0, .add r[205] r[209] r[202]]

def test : Ops :=
  [.sub r[33] r[30] r[202], .ediv r[33] r[33] r[33], .mul r[33] r[33] r[204]]

def fetch : Ops :=
  [.add r[24] r[207] r[202], .load r[24] r[24],
   .add r[203] r[208] r[202], .load r[203] r[203]]

/-- 26 and 27 receive the two count addresses, own side first. -/
def locate : Ops :=
  [.add r[24] r[221] r[24], .mul r[26] r[203] r[30],
   .add r[27] r[24] r[30], .sub r[27] r[27] r[26], .add r[26] r[24] r[26]]

def probe : Ops := [.load r[201] r[27], .add r[200] r[27] r[31]]

def prepare : Text := .seq (block fetch) (.seq (block locate) (block probe))

def target : Ops :=
  [.load r[28] r[26], .add r[29] r[26] r[31], .add r[29] r[29] r[28]]

def push : Ops :=
  [.store r[29] r[202], .add r[28] r[28] r[32], .store r[26] r[28]]

def move : Ops := [.add r[202] r[202] r[32]]

def advance : Text := .seq (block move) (block test)

def record : Text := .seq (block target) (block push)

/-- Even when the burst exhausts the quota, the triggering ID is recorded. -/
def round : Text :=
  .seq prepare (.seq Burst.burst (.seq record advance))

def loop : Text := .whilePos r[33] round

def scan : Text := .seq (block setup) (.seq (block test) loop)

def root : Text := .seq Middle.clearLanes scan

theorem root_clean : coinFree (lowered root) = true := rfl

/-- Two u-word count arrays followed by two u-word ID arrays.
The four regions can appear in any order. -/
structure Space (w : Window) (p : Bases) (u B : ℕ) : Prop where
  homeHigh : 256 < p.home
  flagsHigh : 256 < p.flags
  outHigh : 256 < p.out
  tmpHigh : 256 < p.tmp
  homeEnd : p.home + u ≤ w.hi
  flagsEnd : p.flags + u ≤ w.hi
  outEnd : p.out + 3*B ≤ w.hi
  tmpEnd : p.tmp + 4*u ≤ w.hi
  sources : apart p.home u p.flags u
  homeOut : apart p.home u p.out (3*B)
  flagsOut : apart p.flags u p.out (3*B)
  homeTmp : apart p.home u p.tmp (4*u)
  flagsTmp : apart p.flags u p.tmp (4*u)
  regions : apart p.out (3*B) p.tmp (4*u)

theorem Space.room (sp : Space w p u B) : 256 < w.hi :=
  sp.homeHigh.trans_le ((Nat.le_add_right ..).trans sp.homeEnd)

theorem Space.count (sp : Space w p u B) : u ≤ w.hi :=
  (Nat.le_add_left ..).trans sp.homeEnd

theorem Space.quota (sp : Space w p u B) : B ≤ w.hi := by
  have := sp.outEnd
  omega

/-- The immutable arguments and columns. -/
structure Sources (p : Bases) (a : Layout u) (side : Fin u → Bool) (m : Memory) : Prop
    extends Middle.Extra p side m where
  home : m 207 = (p.home : ℤ)
  dictionary : Pilot.B.KeysAt m p.home a.home

structure Input (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) (m : Memory) : Prop
    extends Sources p a side m where
  rows : m 202 = (u : ℤ)
  quota : m 204 = (B : ℤ)

def regs : Finset ℕ := insert ctl (rg 20 14 ∪ rg 200 6)

def scratch (p : Bases) (u : ℕ) := regs ∪ rg p.tmp (4*u)

def writes (p : Bases) (u n : ℕ) := scratch p u ∪ rg p.out (3*n)

theorem mem_regs {q : ℕ} : q ∈ regs ↔
    q = 256 ∨ (20 ≤ q ∧ q < 34) ∨ (200 ≤ q ∧ q < 206) := by
  simp only [regs, show ctl = 256 from rfl, Finset.mem_insert, Finset.mem_union, mem_rg]

theorem mem_scratch {q : ℕ} : q ∈ scratch p u ↔
    q ∈ regs ∨ p.tmp ≤ q ∧ q < p.tmp+4*u := by
  rw [scratch, Finset.mem_union, mem_rg]

theorem mem_writes {q : ℕ} : q ∈ writes p u n ↔
    (q ∈ regs ∨ p.tmp ≤ q ∧ q < p.tmp+4*u) ∨ p.out ≤ q ∧ q < p.out+3*n := by
  rw [writes, Finset.mem_union, mem_rg, mem_scratch]

theorem ctrl_mem : ctl ∈ regs := Finset.mem_insert_self ..

theorem regs_sub : regs ⊆ writes p u n :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem writes_mono (le : n ≤ B) : writes p u n ⊆ writes p u B :=
  Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (Nat.mul_le_mul_left 3 le))

theorem Space.protect (sp : Space w p u B) :
    Disjoint (writes p u B) (rg p.home u ∪ rg p.flags u) := by
  apply Finset.disjoint_left.mpr
  intro q hq src
  have := sp.homeHigh
  have := sp.flagsHigh
  have ho := sp.homeOut
  have ht := sp.homeTmp
  have fo := sp.flagsOut
  have ft := sp.flagsTmp
  unfold apart at ho ht fo ft
  rw [mem_writes, mem_regs] at hq
  simp only [Finset.mem_union, mem_rg] at src
  omega

theorem Sources.keep (data : Sources p a side m) (sp : Space w p u B)
    (fr : SameOutside (writes p u B) m v) : Sources p a side v := by
  have := sp.outHigh
  have := sp.tmpHigh
  have keep (q : ℕ) (lo : 207 ≤ q) (hi : q ≤ 221) : v q = m q :=
    fr q (by rw [mem_writes, mem_regs]; omega)
  have src (q : ℕ) (hq : q ∈ rg p.home u ∪ rg p.flags u) : v q = m q :=
    fr q (fun hit => Finset.disjoint_left.mp sp.protect hit hq)
  exact ⟨⟨(keep _ (by decide) (by decide)).trans data.flags,
    (keep _ (by decide) (by decide)).trans data.out,
    (keep _ (by decide) (by decide)).trans data.tmp,
    fun i => (src _ (Finset.mem_union_right _ (mem_rg.mpr ⟨by omega, by omega⟩))).trans
      (data.bits i)⟩, (keep _ (by decide) (by decide)).trans data.home,
    fun i => (src _ (Finset.mem_union_left _ (mem_rg.mpr ⟨by omega, by omega⟩))).trans
      (data.dictionary i)⟩

theorem Space.preserve (sp : Space w p u B) (le : n ≤ B)
    (fr : SameOutside (scratch p u) m v) {ws : List ℤ}
    (len : ws.length = 3*n) (out : WordsAt m p.out ws) : WordsAt v p.out ws := by
  apply wordsAt_frame out fr
  apply Finset.disjoint_left.mpr
  intro q hq hw
  have := sp.outHigh
  have sep := sp.regions
  unfold apart at sep
  rw [mem_scratch, mem_regs] at hq
  rw [mem_rg] at hw
  omega

end CVPRelease.RootPass
