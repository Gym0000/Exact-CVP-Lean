module

public import LinftySVP.Layered.Main.Model
public import LinftySVP.Layered.Lib.Arrays
public import LinftySVP.Layered.Lib.Regs
public import LinftySVP.Layered.Lib.Blocks
public import LinftySVP.Preprocessing.ClosureB07Polynomial
@[expose] public section


noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured Constructors.Resources Model
open scoped Classical
open Preprocessing.ClosureB07Polynomial

structure Input where
  n : ℕ
  B : RationalBasis n
  valid : ValidInput B

abbrev Input.S (a : Input) := inputSize a.B
/-- A DFS level can park occurrence lists, independent of the table recycled
between searches. The polynomial summand reserves input, output and kernel
scratch. Units here are addressable integer cells. -/
def hMajor (n : ℕ) := 8 * 32^14 * (n+2)^94
def pageFactor (n S : ℕ) := (4*n+16)*(hMajor n)^5 + (n+S+2)^2048
def scaleCountBound (n S : ℕ) := 54*(n+S+1)^7+1
def bootstrapWords (n S : ℕ) := 8+2*n*n+2*n+2*scaleCountBound n S
def page (n S : ℕ) := 3^n * pageFactor n S
def bootstrapBits (n S : ℕ) := n+S+Implementation.ClosureThreshold.width n S+scaleCountBound n S+
  (2*n+312*S^4+14+54*(n+S+1)^7*(4*n^3+12))
def cap (n S : ℕ) := 258 + S + bootstrapWords n S + (treeDepth n+100)*page n S

structure Window where
  ptr : ℕ
  hi : ℕ
  width : ℕ
  above : 257 < ptr

def primeBits (a : Input) := determinantEncodingBound a.B + 19*a.n + a.n*candidateEncodingBound a.B +
  36*hMajor a.n+24

def meshBits (a : Input) := 2*(primeBits a + a.S + candidateEncodingBound a.B +
  (depthSearchBound a.n+1)*(4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B) + 10*a.n)+17

def payloadBits (a : Input) := bootstrapBits a.n a.S + primeBits a + meshBits a +
  (6*a.S+7) + 10^20*(a.n+a.S+2)^256
def stdWidth (a : Input) := 100*(a.n+a.S+payloadBits a+2)^6

def rootWindow (a : Input) : Window := ⟨258,cap a.n a.S,stdWidth a,by decide⟩

def Window.env (w : Window) (L : ℕ) : Envelope :=
  ⟨w.hi, w.width + addressBits (max w.hi L) + 2⟩

def Window.unit (w : Window) (L : ℕ) := price (addressBits (max w.hi L)) (w.env L).width

/-- The bank owns the compiler control cell. Direct registers 0, 1 and 2
contain the packet pointer, break-cell pointer and high endpoint. The break
cell is separate from both the bank and the addressed packet. -/
def packet (w : Window) (xs : List ℤ) : HProp :=
  hexists fun v : Fin 256 → ℤ => fun h =>
    (v 0 = w.ptr ∧ v 1 = 257 ∧ v 2 = w.hi) ∧
    (Regs bank 0 v ∗ IsArray w.ptr (↑xs.length :: xs) ∗
      Pool 257 (w.ptr+xs.length+1) w.hi) h

def raw (a : Input) : HProp := fun h =>
  h = Heap.slice (Finset.range (cap a.n a.S)) (loadBits (encodeBasis a.B))

end LinftySVP.Layered.Main
