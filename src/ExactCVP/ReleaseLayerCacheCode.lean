import ExactCVP.ReleaseCacheLeaf
import ExactCVP.ReleaseCutGram
import ExactCVP.ReleaseWindowTable
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-! # A single reverse layer, starting from the original packed input

The two Gram calls have different source pointers, ranks and scales. The
first stops at the requested offset. The second runs to completion on the
suffix, with its own destination above the two score arrays. All addresses
are computed by the text. No array is initialized by the caller except the
original packed columns and target.
-/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {m n : ℕ}

/-- The current columns in column order. The score view uses the opposite order. -/
def columns (X : Data m n) (y : Column m) (k : ℕ) : Data m (n-k) :=
  fun j i => projected X y k i j

def rhs (X : Data m n) (y : Column m) (k : ℕ) := (GramCore.run X y k).target

def current (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) :=
  cache (scale X y D k) (columns X y k) (rhs X y k)

def source (F m k : ℕ) := F + k*m
def matrix (F m n : ℕ) := WindowTable.base F m n
def target (F m n k : ℕ) := WeightJoin.targetBase (matrix F m n) m (n-k)
def pivots (F m n k : ℕ) := target F m n k + m
def cacheBase (F m n k : ℕ) := pivots F m n k + m*(n-k) + m
def next (F m n k : ℕ) := cacheBase F m n k + CacheRAM.cells (n-k)

/-- Arbitrary position of the original packed array below the incoming frontier. -/
structure Layout (g F m n : ℕ) : Prop where
  high : 265 ≤ g
  stop : g + (n+1)*m ≤ F

structure Input (g F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (v : Memory) : Prop where
  dim : v 160 = ↑m
  rank : v 161 = ↑n
  base : v 162 = ↑g
  den : v 163 = D
  cursor : v 164 = ↑F
  offset : v 170 = ↑k
  original : GramRAM.Packed v g X y

/-- 180 is the packed suffix, 181 its common scale, 182 and 183 the score
arrays, 184 the cache, 185 the exclusive frontier, and 186 the current rank. -/
structure Ports (F m n k : ℕ) (d : ℤ) (u : Memory) : Prop where
  cols : u 180 = ↑(source F m k)
  den : u 181 = d
  mat : u 182 = ↑(matrix F m n)
  vec : u 183 = ↑(target F m n k)
  dest : u 184 = ↑(cacheBase F m n k)
  cursor : u 185 = ↑(next F m n k)
  rank : u 186 = ↑(n-k)

/-- Install the true cut and keep a copy of the input scale across CutGram. -/
def loadOps : Ops :=
  [.const r[20] 0, .add r[210] r[160] r[20], .add r[211] r[164] r[20],
   .add r[212] r[162] r[20], .add r[216] r[161] r[20],
   .add r[217] r[170] r[20], .add r[243] r[163] r[20]]

def projectText : Text :=
  .seq (block loadOps) (.seq CutGram.cutText
    (.seq (block WindowTable.shapeOps) WindowTable.transposeText))

/-- The exhausted visit counter is zero. Save all four operands and the
current rank before the cache descriptors replace the transpose registers. -/
def exportOps : Ops :=
  [.add r[180] r[206] r[217], .add r[181] r[234] r[217],
   .add r[182] r[232] r[217], .add r[183] r[216] r[217],
   .add r[186] r[231] r[217]]

def reserveOps : Ops :=
  [.add r[211] r[183] r[230], .mul r[213] r[230] r[186],
   .add r[213] r[211] r[213], .add r[184] r[213] r[230]]

/-- Reserve the square, three vectors and the scale cell, even at rank zero. -/
def advanceOps : Ops :=
  [.mul r[185] r[186] r[186], .add r[185] r[184] r[185],
   .add r[185] r[185] r[186], .add r[185] r[185] r[186],
   .add r[185] r[185] r[186], .const r[20] 1, .add r[185] r[185] r[20]]

def installOps : Ops :=
  [.add r[210] r[230] r[217], .add r[212] r[180] r[217],
   .add r[216] r[186] r[217], .add r[230] r[184] r[217],
   .add r[231] r[181] r[217]]

def setupText : Text :=
  .seq (block exportOps) (.seq (block reserveOps) (.seq (block advanceOps) (block installOps)))

def prepareText : Text := .seq projectText setupText
def text : Text := .seq prepareText CacheRAM.fullText
def prepareProgram := GramRAM.code prepareText
def program := GramRAM.code text

theorem project_size : (lowered projectText).size = 132 := rfl
theorem prepare_size : (lowered prepareText).size = 153 := rfl
theorem size : (lowered text).size = 316 := rfl
theorem length (pc : ℕ) : (program pc).length = 316 := GramRAM.code_length ..
theorem prepare_clean : coinFree (lowered prepareText) = true := rfl
theorem clean : coinFree (lowered text) = true := rfl

def projectTicks (m n k : ℕ) :=
  7 + (CutGram.ticks m n k + (6 + (5 +
    (ColumnRAM.gatherTicks (m*(n-k)) 7 + ColumnRAM.gatherTicks m 3))))
def prepareTicks (m n k : ℕ) := projectTicks m n k + (5 + (4 + (7 + 5)))
def ticks (m n k : ℕ) := prepareTicks m n k + CacheRAM.fullTicks m (n-k)

/-- Write allowance shared by all prefixes up to the specified frontier. -/
def region (F stop : ℕ) : Finset ℕ :=
  rg 20 21 ∪ rg 180 7 ∪ rg 200 44 ∪ {256} ∪ Finset.Ico F stop

def writes (F m n k : ℕ) := region F (next F m n k)
def prepareWrites (F m n k : ℕ) := region F (pivots F m n k)

theorem mem_region {i F stop : ℕ} : i ∈ region F stop ↔
    (20 ≤ i ∧ i ≤ 40) ∨ (180 ≤ i ∧ i ≤ 186) ∨ (200 ≤ i ∧ i ≤ 243) ∨
    i = 256 ∨ F ≤ i ∧ i < stop := by
  simp only [region, Finset.mem_union, mem_rg, Finset.mem_singleton, Finset.mem_Ico]
  omega

#print axioms loadOps
#print axioms projectText
#print axioms exportOps
#print axioms reserveOps
#print axioms advanceOps
#print axioms installOps
#print axioms setupText
#print axioms prepareProgram
#print axioms program
#print axioms length
#print axioms clean

end CVPRelease.LayerCache
