import ExactCVP.ReleaseGroupOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseDistinctRows

/-!
# Reading a group descriptor and copying three projections

The stream and descriptor registers are those of GroupOrder. The three source
pointers, dimension and raw count are those of LabelMaterial. The caller sets
209 to the zero-based group number and 231 through 233 to the destinations.
The only new storage is the three output regions and fixed low registers.
-/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory Program addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Split (IntTable)

/-- Double the group number, add the descriptor base and prepare a unit. -/
def indexOps : Ops :=
  [.add r[215] r[209] r[209], .add r[215] r[204] r[215], .const r[23] 1]

/-- The two indirect reads produce the relative start in 216 and the count
in 22. Install the absolute stream address in 204 and the ID stride in 215. -/
def readOps : Ops :=
  [.load r[216] r[215], .add r[215] r[215] r[23], .load r[22] r[215],
   .mul r[214] r[204] r[23], .add r[204] r[201] r[216], .const r[215] 2]

def header : Text := .seq (block indexOps) (block readOps)

/-- Connect a resident table, destination and stride to the gather ABI. -/
def bindOps (src dst dim : Fin 256) : Ops :=
  [.const r[23] 1, .mul r[218] src r[23], .mul r[217] dst r[23], .mul r[219] dim r[23]]

def copy (src dst dim : Fin 256) : Text :=
  .seq (block (bindOps src dst dim)) DistinctRows.gather

/-- Restore the descriptor base so later calls can reuse the same arrays. -/
def restoreOps : Ops := [.const r[23] 1, .mul r[204] r[214] r[23]]

def body : Text :=
  .seq (copy ⟨229, by decide⟩ ⟨231, by decide⟩ ⟨210, by decide⟩)
    (.seq (copy ⟨230, by decide⟩ ⟨232, by decide⟩ ⟨210, by decide⟩)
      (copy ⟨224, by decide⟩ ⟨233, by decide⟩ ⟨215, by decide⟩))

def groupSlice : Text := .seq header (.seq body (block restoreOps))

def program (pc : ℕ) : Program := fragment ctl (lowered groupSlice) pc

theorem groupSlice_clean : coinFree (lowered groupSlice) = true := rfl
theorem groupSlice_size : (lowered groupSlice).size = 101 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 101 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, groupSlice_size]

def copyTicks (k p : ℕ) := 4 + DistinctRows.gatherTicks k p
def bodyTicks (k m : ℕ) := copyTicks k m + (copyTicks k m + copyTicks k 2)
def ticks (k m : ℕ) := 9 + (bodyTicks k m + 2)

theorem ticks_eq (k m : ℕ) : ticks k m = 38 + k*(16*m+61) := by
  simp only [ticks, bodyTicks, copyTicks, DistinctRows.gather_rate]
  ring

theorem ticks_le (k m : ℕ) : ticks k m ≤ (k+1)*(16*m+61) := by
  rw [ticks_eq, Nat.succ_mul k]
  omega

/-- The address width includes the enclosing program counter limit. -/
def timeBound (k m w a : ℕ) :=
  (1 + 3*a + Nat.pow (w+a+3) 2) * ((k+1)*(16*m+61))

theorem time_le (W : Window) (L k m : ℕ) :
    W.unit L * ticks k m ≤ timeBound k m W.width (addressBits (max W.hi L)) := by
  rw [MatVec.price_eq]
  exact Nat.mul_le_mul_left _ (ticks_le k m)

/-- All addresses are absolute. Inputs may coincide wherever their words agree. -/
structure Bases where
  mid : ℕ
  delta : ℕ
  pairs : ℕ
  sorted : ℕ
  desc : ℕ
  outW : ℕ
  outZ : ℕ
  outIDs : ℕ

structure Args (B : Bases) (r m j : ℕ) (s : Memory) : Prop where
  sorted : s 201 = (B.sorted : ℤ)
  desc : s 204 = (B.desc : ℤ)
  index : s 209 = (j : ℤ)
  dim : s 210 = (m : ℤ)
  rows : s 221 = (r : ℤ)
  pairs : s 224 = (B.pairs : ℤ)
  mid : s 229 = (B.mid : ℤ)
  delta : s 230 = (B.delta : ℤ)
  outW : s 231 = (B.outW : ℤ)
  outZ : s 232 = (B.outZ : ℤ)
  outIDs : s 233 = (B.outIDs : ℤ)

def sources (B : Bases) (r g m : ℕ) :=
  rg B.mid (r*m) ∪ rg B.delta (r*m) ∪ rg B.pairs (r*2) ∪ rg B.sorted r ∪ rg B.desc (2*g)

def outputs (B : Bases) (k m : ℕ) :=
  rg B.outW (k*m) ∪ (rg B.outZ (k*m) ∪ rg B.outIDs (k*2))

def headRegs : Finset ℕ := {22,23,204,214,215,216}
def copyRegs : Finset ℕ := {217,218,219} ∪ DistinctRows.gatherRegs
def copyWrites (dst k p : ℕ) := copyRegs ∪ rg dst (k*p)
def bodyWrites (B : Bases) (k m : ℕ) := copyRegs ∪ outputs B k m
def writes (B : Bases) (k m : ℕ) := headRegs ∪ bodyWrites B k m

/-- Capacity c can be the raw count or any sufficient number of rows.
The number of descriptors g is used for bounds only. -/
structure Layout (W : Window) (B : Bases) (r g m c : ℕ) : Prop where
  mid : Area W B.mid (r*m)
  delta : Area W B.delta (r*m)
  pairs : Area W B.pairs (r*2)
  sorted : Area W B.sorted r
  desc : Area W B.desc (2*g)
  outW : Area W B.outW (c*m)
  outZ : Area W B.outZ (c*m)
  outIDs : Area W B.outIDs (c*2)
  free : Disjoint (sources B r g m) (outputs B c m)
  wz : Disjoint (rg B.outW (c*m)) (rg B.outZ (c*m))
  wi : Disjoint (rg B.outW (c*m)) (rg B.outIDs (c*2))
  zi : Disjoint (rg B.outZ (c*m)) (rg B.outIDs (c*2))

/-- Specification of the published cells at a single valid index. Neither
the offset nor the ordered raw IDs are entry register arguments. -/
structure Slice (B : Bases) (g j a : ℕ) {r : ℕ} (is : List (Fin r)) (s : Memory) : Prop where
  index : j < g
  positive : 0 < is.length
  bound : a + is.length ≤ r
  start : s (B.desc+2*j) = (a : ℤ)
  count : s (B.desc+2*j+1) = (is.length : ℤ)
  stream : WordsAt s (B.sorted+a) (Radix.encode is)

structure Tables (B : Bases) {r m : ℕ} (X Y : IntTable r m) (D : IntTable r 2)
    (s : Memory) : Prop where
  mid : Edge.TableAt s B.mid X
  delta : Edge.TableAt s B.delta Y
  pairs : Edge.TableAt s B.pairs D

structure Fits (w : ℕ) {r m : ℕ} (X Y : IntTable r m) (D : IntTable r 2) : Prop where
  mid : Edge.FitsTable w X
  delta : Edge.FitsTable w Y
  pairs : Edge.FitsTable w D

#print axioms groupSlice
#print axioms program
#print axioms ticks
#print axioms timeBound
#print axioms groupSlice_clean
#print axioms ticks_eq
#print axioms time_le

end CVPRelease.GroupSlice
