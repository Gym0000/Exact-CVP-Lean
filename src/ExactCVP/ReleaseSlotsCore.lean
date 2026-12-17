import ExactCVP.ReleaseSlotsOrder

/-!
# Dictionary scan on the word RAM

The calling convention is the one used by `Groups.Input`. Register 207 now
points at just one word per identifier. No initial contents of this array,
the control cell or the work registers are prescribed.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Slots

variable {w : Window} {u src dst out k j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys : List (Fin u)} {i : Fin u}

/-- Additional space beyond the two radix arrays. -/
structure Space (w : Window) (src dst out u : ℕ) : Prop where
  high : 256 < out
  bound : out + u ≤ w.hi
  keys : apart src u out u
  ids : apart dst u out u

/-- The two read-only arrays may overlap during the stand-alone scan. -/
structure Layout (w : Window) (src dst out : ℕ) (f : Fin u → ℕ) : Prop
    extends Space w src dst out u where
  sourceHigh : 256 < src
  destHigh : 256 < dst
  sourceEnd : src + u ≤ w.hi
  destEnd : dst + u ≤ w.hi
  keyWidth : ∀ i, (f i).size ≤ (w.env 0).width

theorem Layout.room (lay : Layout w src dst out f) : 256 < w.hi :=
  lay.high.trans_le ((Nat.le_add_right ..).trans lay.bound)

theorem Layout.count (lay : Layout w src dst out f) : u ≤ w.hi :=
  (Nat.le_add_left ..).trans lay.bound

theorem Space.layout {b : ℕ} (sp : Space w src dst out u) (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) : Layout w src dst out f :=
  ⟨sp, lay.sourceHigh, lay.destHigh, lay.sourceEnd, lay.destEnd, (lay.fits bound).keys⟩

/-- 20 is the offset, 21 the remaining count, 23 the unit. The previous key
and current start in 26 and 28 are both zero before the first load. -/
def setup : Ops :=
  [.const r[20] 0, .add r[21] r[202] r[20], .const r[23] 1,
   .const r[26] 0, .const r[28] 0]

/-- Register 24 survives both the second load and the group test. -/
def fetch : Ops := Groups.fetch

/-- The machine has total integer division. The nonnegative key gap divided
by itself is the change bit, including zero on a repeated key. -/
def changeKey : Ops :=
  [.sub r[27] r[25] r[26], .add r[26] r[26] r[27], .ediv r[27] r[27] r[27]]

/-- Add either zero or the distance from the previous start to the current offset. -/
def selectStart : Ops :=
  [.sub r[29] r[20] r[28], .mul r[29] r[29] r[27], .add r[28] r[28] r[29]]

/-- The only indirect write in the scan, addressed by the loaded ID. -/
def put : Ops := [.add r[24] r[207] r[24], .store r[24] r[28]]

def visit : Text :=
  .seq (block fetch) (.seq (block changeKey) (.seq (block selectStart) (block put)))

def round : Text := .seq visit (block Radix.nextOps)

/-- Fixed text. There are two indirect loads and one indirect store per row. -/
def scan : Text := .seq (block setup) (.whilePos r[21] round)

theorem scan_clean : coinFree (lowered scan) = true := rfl

def regs : Finset ℕ := Radix.motion ∪ Radix.auxRegs

def writes (out u : ℕ) : Finset ℕ := regs ∪ rg out u

/-- All possible changes in one iteration, including the loop transfer. -/
def touch (out : ℕ) (i : Fin u) : Finset ℕ := insert (out+i.val) regs

theorem mem_regs {x : ℕ} : x ∈ regs ↔
    x = 20 ∨ x = 21 ∨ x = 23 ∨ x = 256 ∨ (24 ≤ x ∧ x < 30) := by
  simp only [regs, Radix.motion, Radix.auxRegs, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, show ctl = 256 from rfl, mem_rg, or_assoc]

theorem regs_low {x : ℕ} (hx : x ∈ regs) : x ≤ 256 := by
  rw [mem_regs] at hx
  omega

theorem mem_writes {x : ℕ} : x ∈ writes out u ↔
    x ∈ regs ∨ (out ≤ x ∧ x < out+u) := by
  rw [writes, Finset.mem_union, mem_rg]

theorem regs_sub : regs ⊆ writes out u := Finset.subset_union_left

theorem touch_sub : touch out i ⊆ writes out u := by
  rw [touch, Finset.insert_subset_iff]
  exact ⟨mem_writes.mpr (Or.inr ⟨by omega, by omega⟩), regs_sub⟩

theorem Layout.protect (lay : Layout w src dst out f) :
    Disjoint (writes out u) (rg src u ∪ rg dst u) := by
  apply Finset.disjoint_left.mpr
  intro x hx inSrc
  rcases Finset.mem_union.mp hx with reg | data
  · have := regs_low reg
    have := lay.sourceHigh
    have := lay.destHigh
    simp only [Finset.mem_union, mem_rg] at inSrc
    omega
  · rcases Finset.mem_union.mp inSrc with key | id
    · exact Finset.disjoint_left.mp (apart_disjoint lay.keys) key data
    · exact Finset.disjoint_left.mp (apart_disjoint lay.ids) id data

theorem save_input (lay : Layout w src dst out f) (len : ys.length = u)
    (input : Groups.Input m src dst out f ys) (fr : SameOutside (writes out u) m v) :
    Groups.Input v src dst out f ys := by
  have high := lay.high
  have reg (x : ℕ) (lo : 200 ≤ x) (hi : x ≤ 207) : v x = m x :=
    fr _ (by rw [mem_writes, mem_regs]; omega)
  obtain ⟨keys, ids⟩ := Finset.disjoint_union_right.mp lay.protect
  refine ⟨(reg _ (by decide) (by decide)).trans input.source,
    (reg _ (by decide) (by decide)).trans input.dest,
    (reg _ (by decide) (by decide)).trans input.rows,
    (reg _ (by decide) (by decide)).trans input.table, ?_, ?_⟩
  · intro x
    have mem : src+x.val ∈ rg src u := mem_rg.mpr ⟨by omega, by omega⟩
    exact (fr _ (fun he => Finset.disjoint_left.mp keys he mem)).trans (input.keys x)
  · apply wordsAt_frame input.ids fr
    simpa only [Radix.encode, List.length_map, len] using ids

/-- Keep the exact step index shared by `Steps` and `PrefixIn` before
passing to the library's budgeted `Runs` judgement. -/
def Exact (w : Window) (t : Text) (m : Memory) (ticks : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ v, Steps w t m v ticks ∧ post v ∧ SameOutside E m v ∧ PrefixIn t m ticks E

variable {t t' : Text} {E F : Finset ℕ} {post next : Memory → Prop}

theorem Exact.runs (h : Exact w t m k E post) : Runs w t m k E post := by
  obtain ⟨z, path, result, fr, pre⟩ := h
  exact ⟨z,k,path,le_rfl,result,fr,pre⟩

theorem Exact.block (ops : Ops) (safe : safeBlock w ops m) (written : writesIn E ops m)
    (value : post (evalBlock ops m)) :
    Exact w (LinftySVP.Layered.block ops) m ops.length E post :=
  ⟨_, Steps.block ops safe, value, evalBlock_frame written, prefixIn_block ops safe written⟩

theorem Exact.mono (h : Exact w t m k E post) (sub : E ⊆ F)
    (value : ∀ v, SameOutside E m v → post v → next v) : Exact w t m k F next := by
  obtain ⟨v,path,r,fr,pre⟩ := h
  exact ⟨v,path,value v fr r,fr.mono sub,prefixIn_mono pre sub⟩

theorem Exact.seq (first : Exact w t m k E post) (sub : E ⊆ F)
    (second : ∀ v, SameOutside E m v → post v → Exact w t' v j F next) :
    Exact w (.seq t t') m (k+j) F next := by
  obtain ⟨v,path,r,fr,pre⟩ := first
  obtain ⟨z,endPath,result,fr',pre'⟩ := second v fr r
  exact ⟨z,path.seq endPath,result,(fr.mono sub).trans fr',
    prefixIn_mono (prefixIn_seq path pre pre') (Finset.union_subset sub (Finset.Subset.refl _))⟩

end CVPRelease.Slots
