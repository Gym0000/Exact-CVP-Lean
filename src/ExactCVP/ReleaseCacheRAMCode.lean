import ExactCVP.ReleaseGramActual
import ExactCVP.ReleaseShearRAM

/-!
# Cache construction from two packed tables

The input uses the four Gram registers 210, 211, 212, 216 and adds the
output base in 230 and D in 231. The output consists of the row-major
square, the original target products, the diagonal, the predecessors and D.
-/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

def targets (a n : ℕ) := a+n*n
def diagonals (a n : ℕ) := targets a n+n
def predecessors (a n : ℕ) := diagonals a n+n
def denominator (a n : ℕ) := predecessors a n+n
def cells (n : ℕ) := n*n+3*n+1

theorem end_eq (a n : ℕ) : denominator a n + 1 = a + cells n := by
  unfold denominator predecessors diagonals targets cells
  omega

/-- Set the outer count, save the original base and set the two matrix cursors. -/
def startOps : Ops :=
  [.const r[30] 1, .mul r[31] r[216] r[30], .mul r[32] r[212] r[30],
   .mul r[33] r[230] r[30], .const r[38] 1, .mul r[39] r[230] r[30]]

def pointersOps : Ops :=
  [.mul r[34] r[216] r[216], .add r[34] r[230] r[34], .add r[35] r[34] r[216],
   .add r[36] r[35] r[216], .add r[37] r[36] r[216]]

def saveOps : Ops := [.store r[37] r[231]]
def initText : Text := .seq (block startOps) (.seq (block pointersOps) (block saveOps))

def resetOps : Ops := [.mul r[40] r[216] r[30], .mul r[212] r[32] r[30]]

def putOps : Ops :=
  [.store r[33] r[220], .add r[33] r[33] r[30], .add r[212] r[212] r[210],
   .sub r[40] r[40] r[30]]

def pairText : Text := .seq dotText (block putOps)
/-- The last call uses the original target, immediately following column n-1. -/
def lineText : Text :=
  .seq (block resetOps) (.seq (.whilePos r[40] pairText) dotText)

/-- Save the previous scale before replacing it with the freshly loaded diagonal. -/
def closeOps : Ops :=
  [.store r[34] r[220], .store r[36] r[38], .load r[38] r[39], .store r[35] r[38]]

def bumpOps : Ops :=
  [.add r[34] r[34] r[30], .add r[35] r[35] r[30], .add r[36] r[36] r[30],
   .add r[39] r[39] r[216], .add r[39] r[39] r[30],
   .add r[211] r[211] r[210], .sub r[31] r[31] r[30]]

def rowText : Text := .seq lineText (.seq (block closeOps) (block bumpOps))
def text : Text := .seq initText (.whilePos r[31] rowText)
def program := code text

def lineTicks (m n : ℕ) := 2 + ((n * (dotTicks m + 4 + 3) + 3) + dotTicks m)
def rowTicks (m n : ℕ) := lineTicks m n + (4 + 7)
def ticks (m n : ℕ) := 12 + (n * (rowTicks m n + 3) + 3)

theorem rate (m n : ℕ) :
    ticks m n = n*n*(10*m+13) + n*(10*m+25) + 15 := by
  unfold ticks rowTicks lineTicks GramRAM.dotTicks
  ring

theorem text_size : (lowered text).size = 69 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 69 := GramRAM.code_length ..
theorem clean : coinFree (lowered text) = true := rfl

def bankWrites := dotWrites ∪ rg 30 11 ∪ {211,212}
def writes (a n : ℕ) := bankWrites ∪ rg a (cells n)
def lineLocal := dotWrites ∪ {33,40,212}
def lineWrites (b n : ℕ) := lineLocal ∪ rg b n

theorem mem_bank {x : ℕ} : x ∈ bankWrites ↔
    (20 ≤ x ∧ x < 25) ∨ (30 ≤ x ∧ x ≤ 40) ∨ x = 211 ∨ x = 212 ∨ x = 220 ∨ x = 256 := by
  simp only [bankWrites, Finset.mem_union, mem_dotWrites, mem_rg,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_line {x b n : ℕ} : x ∈ lineWrites b n ↔
    (x = 220 ∨ (20 ≤ x ∧ x < 25) ∨ x = 256) ∨
    x = 33 ∨ x = 40 ∨ x = 212 ∨ b ≤ x ∧ x < b+n := by
  simp only [lineWrites, lineLocal, Finset.mem_union, mem_dotWrites, mem_rg,
    Finset.mem_insert, Finset.mem_singleton]
  omega


variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

/-- Both source arrays include the appended column. Only the output is written. -/
structure Layout (W : Window) (p q a m n : ℕ) : Prop where
  pLow : 257 < p
  qLow : 257 < q
  low : 257 < a
  pEnd : p+(n+1)*m ≤ W.hi
  qEnd : q+(n+1)*m ≤ W.hi
  top : a+cells n ≤ W.hi
  pivots : Disjoint (rg p ((n+1)*m)) (rg a (cells n))
  originals : Disjoint (rg q ((n+1)*m)) (rg a (cells n))

theorem Layout.room (h : Layout W p q a m n) : 256 < W.hi := by
  have := h.low
  have := h.top
  omega

theorem Layout.count (h : Layout W p q a m n) : n ≤ W.hi := by
  have t := h.top
  unfold cells at t
  omega

theorem Layout.dim (h : Layout W p q a m n) : m ≤ W.hi := by
  have t := h.pEnd
  rw [Nat.succ_mul] at t
  omega

theorem Layout.pair (h : Layout W p q a m n) (i : Fin n) (j : ℕ) (hj : j ≤ n) :
    DotLayout W (p+i.val*m) (q+j*m) m := by
  have := Edge.row_end i m
  have := Nat.mul_le_mul_right m hj
  have hp := h.pLow
  have hq := h.qLow
  have pe := h.pEnd
  have qe := h.qEnd
  rw [Nat.succ_mul] at pe qe
  constructor <;> omega

structure Input (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (S : Table m n)
    (s : Memory) : Prop where
  dim : s 210 = (m : ℤ)
  pivot : s 211 = (p : ℤ)
  original : s 212 = (q : ℤ)
  count : s 216 = (n : ℤ)
  dest : s 230 = (a : ℤ)
  den : s 231 = D
  xs : Packed s q X y
  ys : Packed s p S.cols S.target

/-- The state denominator and projected target play no part in the dot products. -/
structure Size (W : Window) (w : ℕ) (D : ℤ) (X : Data m n) (y : Column m)
    (S : Table m n) : Prop where
  positive : 0 < D
  den : bits D ≤ (W.env 0).width
  xs : Small w X y
  vs : Edge.FitsTable w S.cols
  wide : 2*w ≤ W.width

theorem uniform (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 2*GramActual.field m n w ≤ W.width) :
    Size W (GramActual.field m n w) D X y (GramCore.run X y n) :=
  ⟨pos,den,small.widen (by rw [GramActual.field_eq]; omega),
    (GramActual.fits ind small n).2.1,wide⟩

#print axioms text
#print axioms program
#print axioms ticks
#print axioms uniform
end CVPRelease.CacheRAM
