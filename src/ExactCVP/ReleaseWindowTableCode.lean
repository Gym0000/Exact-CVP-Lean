import ExactCVP.ReleaseWindowStep
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseProjectRows
import ExactCVP.ReleaseScaledWeights
import ExactCVP.ReleaseWeightJoin
import ExactCVP.ReleaseGramRebase

/-!
# Preparing the operands of the shared weight table

The initial cut registers are 210 (m), 211 (next free), 212 (columns),
216 (n), 217 (cut). The remaining inputs are 233 (count), 243 (D),
244 (child pointer), 245 (precision rank), 56 and 57 (signed variance).
The exhausted Gram counter in 217 supplies zero until the final exports.
-/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

/-- Save the physical multiplier and make both views of the suffix shape. -/
def shapeOps : Ops :=
  [.mul r[234] r[243] r[214],
   .add r[200] r[210] r[217], .add r[204] r[216] r[217], .add r[206] r[211] r[217],
   .add r[230] r[210] r[217], .add r[231] r[216] r[217]]

/-- 214 points to the complete projected target. Skip all m words before writing. -/
def pointerOps : Ops :=
  [.mul r[213] r[200] r[204], .add r[214] r[206] r[213],
   .add r[215] r[214] r[200], .add r[216] r[215] r[213],
   .add r[232] r[215] r[217]]

def childOps : Ops :=
  [.add r[214] r[244] r[217], .add r[216] r[216] r[230],
   .mul r[213] r[233] r[231], .add r[239] r[216] r[213]]

def matrixText := ColumnRAM.gather r[213] ColumnRAM.matrixOps
def targetText := ColumnRAM.gather r[230] ColumnRAM.targetOps
def childrenText := ColumnRAM.gather r[213] ColumnRAM.targetOps

def transposeText : Text :=
  .seq (block pointerOps) (.seq matrixText targetText)

def arraysText : Text :=
  .seq CutGram.cutText (.seq (block shapeOps) (.seq transposeText
    (.seq (block childOps) childrenText)))

def countOps : Ops := [.add r[20] r[233] r[217]]

/-- Count bits in N, cube the original rank, and stage the unreduced quotient. -/
def precisionOps : Ops :=
  [.mul r[22] r[245] r[245], .mul r[22] r[22] r[245],
   .add r[235] r[21] r[22], .const r[22] 3, .add r[235] r[235] r[22],
   .add r[20] r[56] r[217], .add r[21] r[57] r[217]]

def exportOps : Ops :=
  [.add r[218] r[21] r[217], .add r[217] r[20] r[217]]

def scalarText : Text :=
  .seq (block countOps) (.seq Setup.sizeText (.seq (block precisionOps)
    (.seq RSA.RAM.Lib.Scalar.normCore (block exportOps))))

def text : Text := .seq arraysText scalarText
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 191 := rfl
theorem length (pc : ℕ) : (program pc).length = 191 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

/-- The matrix begins immediately after the Gram destination. -/
def base (f m n : ℕ) := f + n*m + m
def next (f m n k N : ℕ) := scoreBase (base f m n) m (n-k) N

def arrayTicks (m n k N : ℕ) :=
  CutGram.ticks m n k + (6 + ((5 + (ColumnRAM.gatherTicks (m*(n-k)) 7 +
    ColumnRAM.gatherTicks m 3)) + (4 + ColumnRAM.gatherTicks (N*(n-k)) 3)))

def scalarTicks (N B : ℕ) := 1 + ((1 + (N.size*7+3)) + (7 + ((22+12*B) + 2)))
def ticks (m n k N B : ℕ) := arrayTicks m n k N + scalarTicks N B

def writes (f m n k N : ℕ) : Finset ℕ :=
  rg 20 220 ∪ {256} ∪ Finset.Ico f (next f m n k N)

theorem mem_writes {a f m n k N : ℕ} :
    a ∈ writes f m n k N ↔ (20 ≤ a ∧ a < 240) ∨ a = 256 ∨
      (f ≤ a ∧ a < next f m n k N) := by
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_singleton, Finset.mem_Ico]
  omega

variable {m n k : ℕ}

/-- Both sources are below the cursor. Their relative order is unrestricted. -/
structure Layout (a c f m n k N : ℕ) : Prop where
  colsHigh : 257 < a
  childHigh : 256 < c
  colsEnd : a + (n+1)*m ≤ f
  childEnd : c + N*(n-k) ≤ f

structure Input (a c f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (n₀ : ℕ) (u : Memory) : Prop where
  cut : CutGram.CutInput f a X y k u
  den : u 243 = D
  origin : u 244 = (c : ℤ)
  count : u 233 = (xs.length : ℤ)
  rank : u 245 = (n₀ : ℤ)
  children : Edge.TableAt u c xs.get

/-- All analysis parameters can be read off the original operands. -/
def rawBits (u : Memory) := bits (u 56) + bits (u 57) + 1
def variance (u : Memory) : ℚ := (u 56 : ℚ) / u 57

def width (m n n₀ L w e Y B : ℕ) :=
  3 * GramActual.field m n w + e + Y + B + L + n₀ + n₀*n₀ + n₀^3 + 3

def window (f m n k N n₀ w e Y B : ℕ) : Window :=
  ⟨258, next f m n k N + n, width m n n₀ N.size w e Y B, by decide⟩

#print axioms text
#print axioms program
#print axioms clean
#print axioms mem_writes
end CVPRelease.WindowTable
