import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseKeyOrder
import ExactCVP.ReleaseLabelMaterial

/-!
# One selection and two physical gathers

The first eight arguments are the usual DistinctRows descriptor. Cells 220 and
221 point at the source and destination of the two-word records. Save the row
destination in 28 while borrowing 217 for the second gather. Cells 22 and 204
carry the count and the restored position stream through the adapter unchanged.
-/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)

/-- Save the first output pointer, install the second table, and supply its stride. -/
def adaptOps : Ops :=
  [.const r[23] 1, .mul r[28] r[217] r[23], .mul r[218] r[220] r[23],
   .const r[219] 2, .mul r[217] r[221] r[23]]

def restoreOps : Ops := [.const r[23] 1, .mul r[217] r[28] r[23]]

def second : Text :=
  .seq (block adaptOps) (.seq DistinctRows.gather (block restoreOps))

/-- The same position stream indexes both dense outputs. -/
def dedupPayload : Text := .seq DistinctRows.distinctRows second

def program (pc : ℕ) : Prog := fragment ctl (lowered dedupPayload) pc

theorem clean : coinFree (lowered dedupPayload) = true := rfl
theorem size : (lowered dedupPayload).size = 281 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 281 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def secondTicks (k : ℕ) := 5 + (DistinctRows.gatherTicks k 2 + 2)
def ticksFor (r m w k : ℕ) := DistinctRows.ticksFor r m w k + secondTicks k
def ticks (r m w : ℕ) := ticksFor r m w r

def adaptWrites : Finset ℕ := {23, 28, 217, 218, 219}
def restoreWrites : Finset ℕ := {23, 217}
def secondWrites (dst k : ℕ) :=
  adaptWrites ∪ (DistinctRows.gatherWrites dst k 2 ∪ restoreWrites)
def writes (B : Bases) (dst r m k : ℕ) :=
  DistinctRows.writes B r k m ∪ secondWrites dst k

/-- The two inputs may overlap. No content is required in either output,
the three selection buffers or the temporary registers. -/
structure Layout (W : Window) (B : Bases) (src dst r m : ℕ) : Prop where
  rows : DistinctRows.Layout W B r m m
  pairs : StableLast.Area W src (r*2)
  out : StableLast.Area W dst (r*2)
  srcWork : Disjoint (rg src (r*2)) (workspace B r)
  srcRows : Disjoint (rg src (r*2)) (rg B.dest (r*m))
  dstWork : Disjoint (rg dst (r*2)) (workspace B r)
  dstRows : Disjoint (rg dst (r*2)) (rg B.dest (r*m))
  dstSource : Disjoint (rg dst (r*2)) (rg B.source (r*m))
  srcDst : Disjoint (rg src (r*2)) (rg dst (r*2))

structure Args (s : Mem) (B : Bases) (src dst r m w : ℕ) : Prop where
  rows : DistinctRows.Args s B r m w
  srcPtr : s 220 = (src : ℤ)
  dstPtr : s 221 = (dst : ℤ)

structure Input (B : Bases) (src dst w : ℕ) (X : IntTable r m) (Y : IntTable r 2)
    (s : Mem) : Prop where
  args : Args s B src dst r m w
  rows : TableAt s B.source X
  pairs : TableAt s src Y

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

theorem mem_secondWrites {a : ℕ} :
    a ∈ secondWrites dst k ↔
      a = 20 ∨ a = 21 ∨ (23 ≤ a ∧ a ≤ 28) ∨ (217 ≤ a ∧ a ≤ 219) ∨
      a = 256 ∨ a ∈ rg dst (k*2) := by
  simp only [secondWrites, Finset.mem_union, adaptWrites, restoreWrites, Finset.mem_insert,
    Finset.mem_singleton, DistinctRows.mem_gatherWrites, mem_rg]
  omega

theorem mem_writes {a : ℕ} :
    a ∈ writes B dst r m k ↔ (20 ≤ a ∧ a < 30) ∨ (200 ≤ a ∧ a ≤ 206) ∨
      (217 ≤ a ∧ a ≤ 219) ∨ a = 256 ∨ a ∈ workspace B r ∨
      a ∈ rg B.dest (k*m) ∨ a ∈ rg dst (k*2) := by
  simp only [writes, Finset.mem_union, DistinctRows.mem_writes, mem_secondWrites,
    DistinctRows.mem_workspace, mem_rg]
  omega

theorem writes_sub (len : k ≤ r) : writes B dst r m k ⊆ writes B dst r m r := by
  intro a ha
  have := Nat.mul_le_mul_right m len
  simp only [mem_writes, mem_rg, DistinctRows.mem_workspace] at ha ⊢
  omega

theorem Layout.gather (lay : Layout W B src dst r m) (len : k ≤ r) :
    DistinctRows.GatherLayout W src B.ids dst r k 2 := by
  have cap := lay.rows.sort.output.bound
  have bound := lay.out.bound
  have sub : rg B.ids k ⊆ workspace B r := (rg_mono len).trans Finset.subset_union_right
  have short := rg_mono (p := dst) (Nat.mul_le_mul_right 2 len)
  exact ⟨lay.pairs, ⟨lay.rows.sort.output.high, by omega⟩, ⟨lay.out.high, by omega⟩,
    Disjoint.mono_right short lay.srcDst, Disjoint.mono sub short lay.dstWork.symm⟩

/-- A compact arrangement with the two pair arrays following the row destination. -/
theorem adjacent_layout {base : ℕ} (high : 256 < base)
    (bound : base+r*m+3*r+r*m+r*2+r*2 ≤ W.hi) :
    Layout W (DistinctRows.adjacent base r m)
      (base+r*m+3*r+r*m) (base+r*m+3*r+r*m+r*2) r m := by
  refine ⟨DistinctRows.Layout.adjacent_layout high (by omega),
    ⟨by omega, by omega⟩, ⟨by omega, bound⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Finset.disjoint_left, DistinctRows.mem_workspace, mem_rg,
      DistinctRows.adjacent] <;> intros <;> omega

#print axioms secondTicks
#print axioms size
#print axioms mem_secondWrites
#print axioms mem_writes
#print axioms writes_sub
#print axioms Layout.gather
#print axioms adaptOps
#print axioms restoreOps
#print axioms second
#print axioms dedupPayload
#print axioms program
#print axioms ticks
#print axioms adjacent_layout

end CVPRelease.DedupPayload
