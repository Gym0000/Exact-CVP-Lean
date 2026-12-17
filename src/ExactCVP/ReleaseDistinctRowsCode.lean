import ExactCVP.ReleaseStableLast
import ExactCVP.ReleasePackRows

/-!
# Last-occurrence selection and physical row transport

The eight descriptor cells starting at 210 specify the untagged signed source,
row count, dimension, width, key base, temporary ID base, restored ID base
and row destination. The single-table entry also installs the payload base
and stride at 218 and 219. For a separate payload these are caller inputs.
-/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog
open Split (IntTable)
open StableLast (Area)

/-- Use the packer's unit to connect the remaining sort arguments. -/
def linkOps : Ops :=
  [.mul r[201] r[215] r[203], .mul r[204] r[216] r[203]]

/-- Restore a unit after sorting and use the original signed table as payload. -/
def aliasOps : Ops :=
  [.const r[23] 1, .mul r[218] r[210] r[23], .mul r[219] r[212] r[23]]

def initOps : Ops := [.const r[23] 1, .mul r[20] r[22] r[23]]

/-- Rank is the returned count minus the number still to be written.
The indirect load obtains an original, zero-based occurrence ID. -/
def pickOps : Ops :=
  [.sub r[21] r[22] r[20], .add r[24] r[204] r[21], .load r[24] r[24],
   .sub r[20] r[20] r[23]]

def pointOps : Ops :=
  [.mul r[24] r[24] r[219], .add r[24] r[218] r[24],
   .mul r[25] r[21] r[219], .add r[25] r[217] r[25], .mul r[26] r[219] r[23]]

/-- Each signed word is forwarded unchanged, then both pointers advance. -/
def moveOps : Ops :=
  [.load r[27] r[24], .store r[25] r[27], .add r[24] r[24] r[23],
   .add r[25] r[25] r[23], .sub r[26] r[26] r[23]]

def copyRow : Text := .whilePos r[26] (block moveOps)
def visit : Text := .seq (block pickOps) (.seq (block pointOps) copyRow)
def gather : Text := .seq (block initOps) (.whilePos r[20] visit)
def selectIDs : Text := .seq PackRows.packRows (.seq (block linkOps) StableLast.stableLast)
def mappedRows : Text := .seq selectIDs gather
def distinctRows : Text := .seq selectIDs (.seq (block aliasOps) gather)
def program (pc : ℕ) : Prog := fragment ctl (lowered distinctRows) pc

theorem gather_clean : coinFree (lowered gather) = true := rfl
theorem selectIDs_clean : coinFree (lowered selectIDs) = true := rfl
theorem mappedRows_clean : coinFree (lowered mappedRows) = true := rfl
theorem distinctRows_clean : coinFree (lowered distinctRows) = true := rfl

def rowTicks (p : ℕ) := p * (5+3) + 3
def visitTicks (p : ℕ) := 4 + (5 + rowTicks p)
def gatherTicks (k p : ℕ) := 2 + (k * (visitTicks p + 3) + 3)

theorem gather_rate (k p : ℕ) : gatherTicks k p = k * (8*p+15) + 5 := by
  unfold gatherTicks visitTicks rowTicks
  ring

def rowRegs : Finset ℕ := rg 24 4 ∪ {256}
def gatherRegs : Finset ℕ := {20, 21, 23} ∪ rowRegs
def copyWrites (q p : ℕ) := rowRegs ∪ rg q p
def gatherWrites (dst k p : ℕ) := gatherRegs ∪ rg dst (k*p)

theorem mem_rowRegs {a : ℕ} : a ∈ rowRegs ↔ (24 ≤ a ∧ a < 28) ∨ a = 256 := by
  simp only [rowRegs, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_gatherRegs {a : ℕ} :
    a ∈ gatherRegs ↔ a = 20 ∨ a = 21 ∨ (23 ≤ a ∧ a < 28) ∨ a = 256 := by
  simp only [gatherRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rowRegs]
  omega

theorem mem_copyWrites {a q p : ℕ} :
    a ∈ copyWrites q p ↔ (24 ≤ a ∧ a < 28) ∨ a = 256 ∨ q ≤ a ∧ a < q+p := by
  rw [copyWrites, Finset.mem_union, mem_rowRegs, mem_rg, or_assoc]

theorem mem_gatherWrites {a dst k p : ℕ} :
    a ∈ gatherWrites dst k p ↔
      a = 20 ∨ a = 21 ∨ (23 ≤ a ∧ a < 28) ∨ a = 256 ∨ dst ≤ a ∧ a < dst+k*p := by
  simp only [gatherWrites, Finset.mem_union, mem_gatherRegs, mem_rg, or_assoc]

/-- A gather can also be invoked independently, with an arbitrary list
of valid IDs. The two read ranges are permitted to overlap. -/
structure GatherLayout (W : Window) (src ids dst n k p : ℕ) : Prop where
  source : Area W src (n*p)
  stream : Area W ids k
  dest : Area W dst (k*p)
  sourceFree : Disjoint (rg src (n*p)) (rg dst (k*p))
  idsFree : Disjoint (rg ids k) (rg dst (k*p))

variable {W : Window} {m : Mem} {n k p src ids dst : ℕ}

structure GatherArgs (m : Mem) (src ids dst k p : ℕ) : Prop where
  source : m 218 = (src : ℤ)
  stride : m 219 = (p : ℤ)
  stream : m 204 = (ids : ℤ)
  count : m 22 = (k : ℤ)
  dest : m 217 = (dst : ℤ)

structure GatherInput (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n))
    (m : Mem) : Prop where
  args : GatherArgs m src ids dst ys.length p
  table : Edge.TableAt m src Y
  read : ∀ j : Fin ys.length, m (ids+j.val) = ((ys.get j).val : ℤ)

/-- The count disambiguates even a table of rows with zero coordinates. -/
structure Materialized (m : Mem) (dst : ℕ) (xs : List (Fin p → ℤ)) : Prop where
  count : m 22 = (xs.length : ℤ)
  table : Edge.TableAt m dst xs.get

#print axioms gather
#print axioms selectIDs
#print axioms mappedRows
#print axioms distinctRows
#print axioms program
#print axioms gatherTicks

end CVPRelease.DistinctRows
