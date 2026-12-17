import ExactCVP.ReleaseGroupsSpec

/-!
# One pass over sorted IDs

200, 201, 202 and 207 hold the key base, ID base, row count and table base.
The result count is in 22. The read-only sources may overlap. Each output
record occupies three consecutive words. No contents of the scratch registers
or of the destination are required at entry.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

/-- Only the data words containing keys need a key-width hypothesis. -/
structure Layout (w : Window) (src dst out : ℕ) (f : Fin u → ℕ) : Prop where
  sourceHigh : 256 < src
  destHigh : 256 < dst
  tableHigh : 256 < out
  sourceEnd : src + u ≤ w.hi
  destEnd : dst + u ≤ w.hi
  tableEnd : out + 3*u ≤ w.hi
  keysApart : apart src u out (3*u)
  idsApart : apart dst u out (3*u)
  keys : ∀ i, (f i).size ≤ (w.env 0).width

theorem Layout.room (lay : Layout w src dst out f) : 256 < w.hi :=
  lay.sourceHigh.trans_le ((Nat.le_add_right ..).trans lay.sourceEnd)

theorem Layout.count (lay : Layout w src dst out f) : u ≤ w.hi :=
  (Nat.le_add_left ..).trans lay.destEnd

structure Input (m : Memory) (src dst out : ℕ) (f : Fin u → ℕ) (ys : List (Fin u)) : Prop where
  source : m 200 = (src : ℤ)
  dest : m 201 = (dst : ℤ)
  rows : m 202 = (u : ℤ)
  table : m 207 = (out : ℤ)
  keys : KeysAt m src f
  ids : WordsAt m dst (Radix.encode ys)

/-- The index, countdown and unit are independent of the data-dependent branch. -/
structure Position (k j : ℕ) (m : Memory) : Prop where
  idx : m 20 = (k : ℤ)
  rem : m 21 = (j : ℤ)
  unit : m 23 = 1

def Triple (m : Memory) (p : ℕ) (d : Desc) : Prop :=
  m p = (d.key : ℤ) ∧ m (p+1) = (d.start : ℤ) ∧ m (p+2) = (d.len : ℤ)

def Table (m : Memory) (out : ℕ) (ds : List Desc) : Prop :=
  ∀ i (hi : i < ds.length), Triple m (out+3*i) ds[i]

theorem Table.append (h : Table m out ds) (last : Triple m (out+3*ds.length) d) :
    Table m out (ds ++ [d]) := by
  intro i hi
  by_cases lt : i < ds.length
  · rw [List.getElem_append_left lt]
    exact h i lt
  · have eq : i = ds.length := by simp at hi; omega
    subst i
    simpa using last

theorem Table.init (h : Table m out (ds ++ [d])) : Table m out ds := by
  intro i hi
  have lt : i < (ds ++ [d]).length := by simp; omega
  simpa only [List.getElem_append_left hi] using h i lt

def regs : Finset ℕ := insert ctl (rg 20 11)

/-- Only the startup registers and control cell are written on an empty scan. -/
def startup : Finset ℕ := {20,21,22,23,26,30,ctl}

/-- Parameterized by the actual record count for a tight write-prefix bound. -/
def writes (out n : ℕ) : Finset ℕ := regs ∪ rg out (3*n)

def footprint (out n : ℕ) : Finset ℕ := if n = 0 then startup else writes out n

theorem mem_regs {i : ℕ} : i ∈ regs ↔ i = 256 ∨ (20 ≤ i ∧ i < 31) := by
  simp [regs, show ctl = 256 from rfl]

theorem mem_writes {i : ℕ} : i ∈ writes out n ↔
    i = 256 ∨ (20 ≤ i ∧ i < 31) ∨ (out ≤ i ∧ i < out + 3*n) := by
  simp only [writes, Finset.mem_union, mem_regs, mem_rg, or_assoc]

theorem writes_mono {l : ℕ} (h : n ≤ l) : writes out n ⊆ writes out l := by
  intro i hi
  rw [mem_writes] at *
  omega

theorem regs_sub : regs ⊆ writes out n := Finset.subset_union_left

theorem startup_sub : startup ⊆ regs := by
  simp [startup, Finset.insert_subset_iff, mem_regs, show ctl = 256 from rfl]

theorem footprint_sub : footprint out n ⊆ writes out n := by
  unfold footprint
  split
  · exact startup_sub.trans regs_sub
  · exact Finset.Subset.refl _

theorem startup_footprint : startup ⊆ footprint out n := by
  unfold footprint
  split
  · exact Finset.Subset.refl _
  · exact startup_sub.trans regs_sub

theorem motion_sub : Radix.motion ⊆ regs := by
  intro i hi
  simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl] at hi
  rw [mem_regs]
  omega

theorem Input.frame (h : Input m src dst out f ys) (lay : Layout w src dst out f)
    (len : ys.length = u) (fr : SameOutside (writes out u) m v) : Input v src dst out f ys := by
  have high := lay.tableHigh
  have reg (i : ℕ) (lo : 200 ≤ i) (hi : i ≤ 207) : v i = m i :=
    fr _ (by rw [mem_writes]; omega)
  refine ⟨(reg 200 (by decide) (by decide)).trans h.source,
    (reg 201 (by decide) (by decide)).trans h.dest, (reg 202 (by decide) (by decide)).trans h.rows,
    (reg 207 (by decide) (by decide)).trans h.table, ?_, ?_⟩
  · intro i
    have low := lay.sourceHigh
    have sep := lay.keysApart
    unfold apart at sep
    exact (fr _ (by rw [mem_writes]; omega)).trans (h.keys i)
  · apply wordsAt_frame h.ids fr
    apply Finset.disjoint_left.mpr
    have low := lay.destHigh
    have sep := lay.idsApart
    unfold apart at sep
    simp only [mem_writes, mem_rg, Radix.encode, List.length_map, len]
    omega

theorem Table.frame (h : Table m out ds) (high : 256 < out)
    (fr : SameOutside (regs ∪ rg (out+3*ds.length) 3) m v) : Table v out ds := by
  intro i hi
  have eq (a : ℕ) (ha : out ≤ a) (hb : a < out+3*ds.length) : v a = m a :=
    fr _ (by simp only [Finset.mem_union, mem_regs, mem_rg]; omega)
  obtain ⟨a,b,c⟩ := h i hi
  exact ⟨(eq _ (by omega) (by omega)).trans a, (eq _ (by omega) (by omega)).trans b,
    (eq _ (by omega) (by omega)).trans c⟩

theorem Table.keep (h : Table m out ds) (high : 256 < out) (fr : SameOutside regs m v) :
    Table v out ds := h.frame high (fr.mono Finset.subset_union_left)

def setup : Ops :=
  [.const r[20] 0, .add r[21] r[202] r[20], .const r[23] 1,
   .const r[22] 0, .const r[26] 0, .const r[30] 0]

/-- First load the row ID, then dereference that ID in the key table. -/
def fetch : Ops :=
  [.add r[24] r[201] r[20], .load r[24] r[24],
   .add r[25] r[200] r[24], .load r[25] r[25]]

/-- 30 is zero initially and one after the first row. On the first row
the guard is exactly one, even for a zero or full-width first key.
Thereafter it is the nonnegative difference from the previous key in 26. -/
def test : Ops :=
  [.mul r[27] r[25] r[30], .sub r[27] r[27] r[26],
   .sub r[24] r[23] r[30], .add r[27] r[27] r[24]]

def renew : Ops :=
  [.const r[27] 0, .add r[28] r[20] r[27], .add r[22] r[22] r[23]]

def branch : Text := .whilePos r[27] (block renew)

/-- Save the key, compute the address of the current record and its length. -/
def prepare : Ops :=
  [.add r[26] r[25] r[27], .const r[30] 1,
   .sub r[24] r[22] r[23], .const r[27] 3, .mul r[24] r[24] r[27],
   .add r[24] r[207] r[24], .add r[29] r[20] r[23], .sub r[29] r[29] r[28]]

/-- Rewrite only the current triple, including its growing length. -/
def emit : Ops :=
  [.store r[24] r[26], .add r[24] r[24] r[23], .store r[24] r[28],
   .add r[24] r[24] r[23], .store r[24] r[29]]

def inspectID : Text := .seq (block fetch) (block test)
def record : Text := .seq (block prepare) (block emit)
def choose : Text := .seq inspectID branch
def visit : Text := .seq choose (.seq record (block Radix.nextOps))

/-- Fixed code, independent of the array length, addresses and key widths. -/
def groupIDs : Text := .seq (block setup) (.whilePos r[21] visit)

theorem groupIDs_clean : coinFree (lowered groupIDs) = true := rfl

end CVPRelease.Groups
