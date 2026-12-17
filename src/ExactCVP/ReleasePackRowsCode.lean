import ExactCVP.ReleasePackRowsKey

/-!
# Fixed text and calling convention

The exponent is copied from 213 for the existing physical doubling loop.
After doubling, 21 and 22 hold the bias and radix. Register 20 counts rows
down, 23 counts coordinates down, and 24 walks forward through the row.
Register 25 holds the prefix and 26 the next signed word, then its digit.
The final store reuses 24. The only high workspace is the key array itself.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)

def startOps : Ops := [.const r[203] 1, .mul r[20] r[213] r[203]]

/-- Establish the radix descriptors once, before testing the row count. -/
def prepareOps : Ops :=
  [.add r[22] r[21] r[21], .mul r[200] r[214] r[203], .mul r[202] r[211] r[203],
   .add r[206] r[213] r[203], .mul r[206] r[206] r[212], .mul r[20] r[211] r[203]]

def setupText : Text := .seq (block startOps) (.seq Setup.powText (block prepareOps))

def openOps : Ops :=
  [.sub r[20] r[20] r[203], .mul r[24] r[20] r[212], .add r[24] r[210] r[24],
   .mul r[23] r[212] r[203], .const r[25] 0]

/-- One direct Horner step, with one genuine indirect read. -/
def hornerOps : Ops :=
  [.load r[26] r[24], .add r[26] r[26] r[21], .mul r[25] r[25] r[22],
   .add r[25] r[25] r[26], .add r[24] r[24] r[203], .sub r[23] r[23] r[203]]

def storeOps : Ops := [.add r[24] r[200] r[20], .store r[24] r[25]]

def rowText : Text := .whilePos r[23] (block hornerOps)
def rowBody : Text := .seq (block openOps) (.seq rowText (block storeOps))

/-- Closed returning text, independent of dimensions, bit widths, and addresses. -/
def packRows : Text := .seq setupText (.whilePos r[20] rowBody)
def program (pc : ℕ) : Program := fragment ctl (lowered packRows) pc

theorem packRows_clean : coinFree (lowered packRows) = true := rfl
theorem packRows_size : (lowered packRows).size = 40 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 40 := by
  rw [program, fragment_length, packRows_size]

def setupTicks (w : ℕ) := 2 + ((1 + (w * (3 + 3) + 3)) + 6)
def rowTicks (d : ℕ) := d * (6 + 3) + 3
def bodyTicks (d : ℕ) := 5 + (rowTicks d + 2)
def packTicks (u d w : ℕ) := setupTicks w + (u * (bodyTicks d + 3) + 3)

theorem pack_rate (u d w : ℕ) :
    packTicks u d w = 15 + 6*w + u*(9*d + 13) ∧
    packTicks u d w ≤ 15 * (1 + w + u*(d+1)) := by
  unfold packTicks setupTicks bodyTicks rowTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (u*d)]

def innerWrites : Finset ℕ := rg 23 4 ∪ {256}
def rowWrites : Finset ℕ := insert 20 innerWrites
def setupWrites : Finset ℕ := rg 20 3 ∪ {200, 202, 203, 206, 256}
def packWrites (dst u : ℕ) : Finset ℕ := setupWrites ∪ (rowWrites ∪ rg dst u)

theorem mem_inner {a : ℕ} :
    a ∈ innerWrites ↔ (23 ≤ a ∧ a < 27) ∨ a = 256 := by
  simp only [innerWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_row {a : ℕ} :
    a ∈ rowWrites ↔ a = 20 ∨ (23 ≤ a ∧ a < 27) ∨ a = 256 := by
  rw [rowWrites, Finset.mem_insert, mem_inner]

theorem mem_setup {a : ℕ} :
    a ∈ setupWrites ↔ (20 ≤ a ∧ a < 23) ∨ a = 200 ∨ a = 202 ∨ a = 203 ∨
      a = 206 ∨ a = 256 := by
  simp only [setupWrites, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_packWrites {a dst u : ℕ} :
    a ∈ packWrites dst u ↔ (20 ≤ a ∧ a < 27) ∨ a = 200 ∨ a = 202 ∨ a = 203 ∨
      a = 206 ∨ a = 256 ∨ (dst ≤ a ∧ a < dst+u) := by
  simp only [packWrites, Finset.mem_union, mem_setup, mem_row, mem_rg]
  omega

/-- A sufficient local operand budget, including the radix when d is zero. -/
def wordWidth (w d : ℕ) : ℕ := keyBits w d + w + 2

variable {W : Window} {u d w src dst : ℕ} {X : IntTable u d} {m v : Memory}

theorem dim_le (w d : ℕ) : d ≤ keyBits w d := Nat.le_mul_of_pos_left d (Nat.succ_pos _)

theorem width_fits (h : keyBits w d + w ≤ W.width) : wordWidth w d ≤ (W.env 0).width := by
  simp only [wordWidth, Window.env]
  omega

theorem width_formula (w d : ℕ) : wordWidth w d = w*d + w + d + 2 := by
  unfold wordWidth keyBits
  ring

/-- Disjointness is on actual cells, so an empty region may start anywhere high. -/
structure Layout (W : Window) (src dst u d : ℕ) : Prop where
  sourceHigh : 256 < src
  destHigh : 256 < dst
  sourceEnd : src + u*d ≤ W.hi
  destEnd : dst + u ≤ W.hi
  separate : Disjoint (rg src (u*d)) (rg dst u)

theorem Layout.room (lay : Layout W src dst u d) : 256 < W.hi :=
  lay.destHigh.trans_le ((Nat.le_add_right ..).trans lay.destEnd)

theorem Layout.count (lay : Layout W src dst u d) : u ≤ W.hi :=
  (Nat.le_add_left ..).trans lay.destEnd

theorem Layout.row (lay : Layout W src dst u d) (i : Fin u) :
    256 < src + i.val*d ∧ src + i.val*d + d ≤ W.hi := by
  refine ⟨lay.sourceHigh.trans_le (Nat.le_add_right ..), ?_⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i d) _).trans lay.sourceEnd

structure Args (m : Memory) (src dst u d w : ℕ) : Prop where
  source : m 210 = (src : ℤ)
  rows : m 211 = (u : ℤ)
  dim : m 212 = (d : ℤ)
  exponent : m 213 = (w : ℤ)
  dest : m 214 = (dst : ℤ)

structure Input (src dst w : ℕ) (X : IntTable u d) (m : Memory) : Prop where
  args : Args m src dst u d w
  table : Edge.TableAt m src X

/-- Between setup and return these registers are read only. -/
structure Ready (m : Memory) (dst u d w : ℕ) : Prop where
  bias : m 21 = (scale w : ℤ)
  base : m 22 = (radix w : ℤ)
  dest : m 200 = (dst : ℤ)
  rows : m 202 = (u : ℤ)
  one : m 203 = 1
  count : m 206 = (keyBits w d : ℤ)

theorem Input.keep (h : Input src dst w X m) (lay : Layout W src dst u d)
    (fr : SameOutside (packWrites dst u) m v) : Input src dst w X v := by
  have high := lay.destHigh
  have reg (a : ℕ) (ha : 210 ≤ a) (hb : a ≤ 255) := fr a (by rw [mem_packWrites]; omega)
  refine ⟨⟨(reg 210 (by decide) (by decide)).trans h.args.source,
    (reg 211 (by decide) (by decide)).trans h.args.rows,
    (reg 212 (by decide) (by decide)).trans h.args.dim,
    (reg 213 (by decide) (by decide)).trans h.args.exponent,
    (reg 214 (by decide) (by decide)).trans h.args.dest⟩, ?_⟩
  intro i j
  have mem := Edge.row_mem src i j
  have free := Finset.disjoint_left.mp lay.separate mem
  rw [mem_rg] at mem free
  have lo := lay.sourceHigh
  exact (fr _ (by rw [mem_packWrites]; omega)).trans (h.table i j)

theorem Ready.keep (h : Ready m dst u d w) (high : 256 < dst)
    (fr : SameOutside (rowWrites ∪ rg dst u) m v) : Ready v dst u d w := by
  constructor
  · exact (fr 21 (by rw [Finset.mem_union, mem_row, mem_rg]; omega)).trans h.bias
  · exact (fr 22 (by rw [Finset.mem_union, mem_row, mem_rg]; omega)).trans h.base
  · exact (fr 200 (by rw [Finset.mem_union, mem_row, mem_rg]; omega)).trans h.dest
  · exact (fr 202 (by rw [Finset.mem_union, mem_row, mem_rg]; omega)).trans h.rows
  · exact (fr 203 (by rw [Finset.mem_union, mem_row, mem_rg]; omega)).trans h.one
  · exact (fr 206 (by rw [Finset.mem_union, mem_row, mem_rg]; omega)).trans h.count

#print axioms packRows
#print axioms program
#print axioms packTicks

end CVPRelease.PackRows
