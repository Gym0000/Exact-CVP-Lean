import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseProjectRows
import ExactCVP.ReleaseBatchSetup
import ExactCVP.ReleaseGramRebase

/-!
# Grid construction from the current column array

The only high input addresses used by the code are those in the completed
flag header. The formulas below describe addresses computed by the machine.
The unused slots in the identity writer's layout are skipped by arithmetic.
-/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

/-- The current matrix, with the row index first. -/
def rows (X : Data m n) : MatVec.Mat m n := fun i j => X j i

def rowBase (a : Bases) (m n : ℕ) := ProjectRows.q a m n 0
def afterRows (a : Bases) (m n : ℕ) := ProjectRows.frontier a m n 0
def unitBase (a : Bases) (m n : ℕ) := BatchSetup.a (afterRows a m n) m n n
def fieldBase (a : Bases) (m n : ℕ) := BatchSetup.fields (afterRows a m n) m n n
def gridBase (a : Bases) (m n : ℕ) := GridRAM.dest m n (fieldBase a m n)
def frontier (a : Bases) (m n g : ℕ) := gridBase a m n + 2*GridRAM.count m n g

theorem rowBase_eq (a : Bases) (m n : ℕ) : rowBase a m n = a.free + n*m + n :=
  ProjectRows.q_eq a m (Nat.zero_le n)

theorem afterRows_eq (a : Bases) (m n : ℕ) :
    afterRows a m n = rowBase a m n + m*n + n := by
  unfold afterRows rowBase ProjectRows.frontier ProjectRows.words
  rw [Nat.sub_zero, Nat.mul_comm m n, Nat.add_assoc]

theorem gridBase_eq (a : Bases) (m n : ℕ) :
    gridBase a m n = fieldBase a m n + QueryRAM.count m n := by
  rw [gridBase, GridRAM.dest, QueryRAM.count, Nat.add_assoc]

theorem unit_end (a : Bases) (m n : ℕ) :
    unitBase a m n + n*n ≤ fieldBase a m n := BatchSetup.square_end ..

theorem unit_start (a : Bases) (m n : ℕ) :
    afterRows a m n ≤ unitBase a m n := by
  unfold unitBase BatchSetup.a BatchSetup.score
  omega

theorem row_high (lay : Layout L m n a) : 257 < rowBase a m n := by
  have := ProjectRows.free_high lay
  rw [rowBase_eq]
  omega

theorem rows_end (a : Bases) (m n : ℕ) :
    rowBase a m n + m*n ≤ afterRows a m n := by rw [afterRows_eq]; omega

theorem after_le (a : Bases) (m n g : ℕ) : afterRows a m n ≤ frontier a m n g := by
  have := unit_end a m n
  have := unit_start a m n
  rw [frontier, gridBase_eq]
  omega

/-- A common scale can be arbitrarily redundant. Canonical reduction
only decreases the magnitude bounds on each of the two words. -/
theorem entry_bound (rep : GramRebase.Represents X y D A t) (small : GramRAM.Small w X y)
    (denBits : bits D ≤ w) : Grid.entryBits A ≤ w := by
  have each (i : Fin m) (j : Fin n) :
      (A i j).num.natAbs.size ≤ w ∧ (A i j).den.size ≤ w := by
    have eq : (X j i : ℚ) / (D : ℚ) = A i j := by
      rw [rep.entry, mul_comm, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr rep.pos.ne')]
    rw [← eq]
    exact LinftySVP.Implementation.FractionNormalize.canonical_width _ _ rep.pos w
      (small.1 j i) denBits
  apply (GridRAM.bits_of_fields A).mpr
  intro z hz
  simp only [GridRAM.fields, Spec.fractions, Spec.rows, List.mem_flatMap,
    List.mem_flatten, List.mem_ofFn] at hz
  obtain ⟨q, ⟨l, ⟨i,rfl⟩, hq⟩, hz⟩ := hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact (each i j).1
  · exact (each i j).2

/-- All three kernels are priced in one window. No window parameter is
a register argument. The actual first free address uses the measured width. -/
def width (m n w : ℕ) :=
  3*GramActual.field m n w + QueryRAM.wordPoly m n w + GridRAM.wordBound m n w

def window (a : Bases) (m n w : ℕ) : Window :=
  ⟨258, frontier a m n w, width m n w, by decide⟩

/-- Move the completed index into the remaining-count slot for the zero cut. -/
def saveOps : Ops := [.add r[248] r[247] r[255], .const r[247] 0]
def restoreOps : Ops := [.add r[247] r[248] r[255], .const r[248] 0]
def handoffOps : Ops := [.add r[209] r[234] r[255]]

/-- Publish base, count, maximum magnitude width and exclusive end. -/
def publishOps : Ops :=
  [.add r[236] r[212] r[255], .add r[237] r[29] r[255],
   .add r[238] r[25] r[255], .add r[239] r[34] r[255]]

def rowText : Text :=
  .seq (block saveOps) (.seq ProjectRows.projectText (block restoreOps))
def normalizeText : Text := .seq BatchSetup.prepare QueryRAM.queryText
def fieldText : Text := .seq rowText normalizeText
def gridText : Text :=
  .seq (block handoffOps) (.seq GridRAM.residentText (block publishOps))
def text : Text := .seq fieldText gridText
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

def indexRegs : Finset ℕ := {247,248}
def outRegs : Finset ℕ := {236,237,238,239}
def rowWrites (a : Bases) (m n : ℕ) :=
  indexRegs ∪ (ProjectRows.writes a m n 0 ∪ indexRegs)
def normalizeWrites (a : Bases) (m n : ℕ) :=
  BatchSetup.prepareWrites (afterRows a m n) m n n ∪ QueryRAM.writes (fieldBase a m n) m n
def fieldWrites (a : Bases) (m n : ℕ) := rowWrites a m n ∪ normalizeWrites a m n
def gridWrites (a : Bases) (m n g : ℕ) :=
  {209} ∪ (GridRAM.residentWrites m n g (fieldBase a m n) ∪ outRegs)
def writes (a : Bases) (m n g : ℕ) := fieldWrites a m n ∪ gridWrites a m n g

def rowTicks (m n : ℕ) := 2 + (ProjectRows.ticks m n 0 + 2)
def fieldTicks (m n w : ℕ) :=
  rowTicks m n + (BatchSetup.prepareTicks n + QueryRAM.ticks m n w)
def gridTicks (m n g : ℕ) := 1 + (8 + GridRAM.ticks m n g + 4)
def ticks (m n w : ℕ) := fieldTicks m n w + gridTicks m n w

theorem row_size : (lowered rowText).size = 136 := rfl
theorem field_size : (lowered fieldText).size = 238 := rfl
theorem size : (lowered text).size = 347 := rfl
theorem length (pc : ℕ) : (program pc).length = 347 := by
  rw [program, fragment_length, size]
theorem field_clean : RSA.Machine.Primitives.coinFree (lowered fieldText) = true := rfl
theorem deterministic : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl

#print axioms rows
#print axioms rowBase_eq
#print axioms afterRows_eq
#print axioms gridBase_eq
#print axioms unit_end
#print axioms unit_start
#print axioms row_high
#print axioms rows_end
#print axioms after_le
#print axioms row_size
#print axioms field_size
#print axioms size
#print axioms field_clean
#print axioms entry_bound
#print axioms window
#print axioms saveOps
#print axioms restoreOps
#print axioms handoffOps
#print axioms publishOps
#print axioms rowText
#print axioms normalizeText
#print axioms fieldText
#print axioms gridText
#print axioms text
#print axioms program
#print axioms ticks
#print axioms writes
#print axioms deterministic
#print axioms length

end CVPRelease.BasisGrid
