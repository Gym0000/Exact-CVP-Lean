import ExactCVP.ReleaseScaledWeights
import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseSetupCounters

/-! # Physical descriptor preparation for one reusable leaf workspace

The only indirect access in the preparation is a load from sums + N - 1.
The three weight-builder words and the cut, pair base and scalar stride
from the variance builder stay in place. Six more words start at 225.
The count in 230 is the batch size. No tape length is an input.
-/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

/-- Physical bases of the five live arrays and the first available word. -/
structure Bases where
  sums : ℕ
  table : ℕ
  rows : ℕ
  qs : ℕ
  mat : ℕ
  free : ℕ

/-- Integer parameters, independent of the table values and of the placement. -/
structure Params where
  a : Bases
  N : ℕ
  n : ℕ
  cut : ℕ
  orig : ℕ
  stride : ℕ
  k : ℕ

/-- Install all invariant ports, initializing the fallback to zero. -/
def headOps : Ops :=
  [.const r[214] 0, .add r[210] r[223] r[214], .add r[211] r[221] r[214],
   .add r[217] r[224] r[214], .add r[218] r[229] r[214], .add r[248] r[225] r[214],
   .add r[249] r[228] r[214], .add r[100] r[230] r[214], .add r[213] r[227] r[214]]

/-- At entry, 21 is the measured binary length. Return the front length
in 20, reverse length in 22 and reverse base in 253 as well as the ports. -/
def finishOps : Ops :=
  [.mul r[255] r[226] r[226], .mul r[255] r[255] r[226],
   .const r[212] 2, .add r[212] r[255] r[212], .mul r[20] r[212] r[21],
   .add r[253] r[213] r[20], .mul r[22] r[251] r[254], .add r[201] r[20] r[22],
   .add r[200] r[213] r[214], .add r[250] r[213] r[201], .add r[219] r[250] r[248]]

def measure : Text := .seq (block PickTicket.fetchTotal) Setup.sizeText
def text : Text := .seq (block headOps) (.seq measure (block finishOps))
def image (pc : ℕ) : Program := fragment ctl (lowered text) pc
def combined : Text := .seq text LeafBatch.text
def combinedImage (pc : ℕ) : Program := fragment ctl (lowered combined) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 35 := rfl
theorem combined_size : (lowered combined).size = 600 := rfl

def headWrites : Finset ℕ := {100,210,211,213,214,217,218,248,249}
def finishWrites : Finset ℕ := {20,22,200,201,212,219,250,253,255}
def writes := headWrites ∪ PickTicket.writes ∪ finishWrites

theorem mem_writes {l : ℕ} :
    l ∈ writes ↔ (20 ≤ l ∧ l < 28) ∨ l = 100 ∨ (200 ≤ l ∧ l ≤ 204) ∨
      (210 ≤ l ∧ l ≤ 219) ∨ (248 ≤ l ∧ l ≤ 250) ∨ l = 253 ∨ l = 255 ∨ l = 256 := by
  simp only [writes, headWrites, finishWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, PickTicket.mem_writes]
  omega

theorem high_out {l : ℕ} (h : 256 < l) : l ∉ writes := by rw [mem_writes]; omega

def ticks (T : ℕ) := 29 + 7 * Nat.clog 2 T

namespace Params
variable (x : Params)

def p := x.orig ^ 3
def front (T : ℕ) := (x.p + 2) * Nat.clog 2 T
def back := x.cut * x.stride
def length (T : ℕ) := x.front T + x.back
def vec (T : ℕ) := x.a.free + x.length T
def dst (T : ℕ) := x.vec T + x.n
def reads (T : ℕ) : Ticket.Reads := [(x.a.sums + (x.N-1), (T : ℤ))]

/-- Only direct registers and the cumulative words need to be in the window.
The larger computed pointers are charged as data. -/
def width (T : ℕ) := x.a.free.size + x.n.size + x.cut.size + 3*x.orig.size +
  x.stride.size + x.k.size + T.size + 10
def W (T : ℕ) : Window := ⟨258, x.a.free, x.width T, Nat.le_refl _⟩

/-- A small address contract suffices for the arithmetic program. -/
structure Fit : Prop where
  high : 257 < x.a.free
  sums : 256 < x.a.sums
  last : x.a.sums + x.N ≤ x.a.free
  table : x.a.table ≤ x.a.free
  rows : x.a.rows ≤ x.a.free
  mat : x.a.mat ≤ x.a.free

/-- All input registers. Register 222, the old total in 25, the previous
precision in 255 and the previous reservation in 213 may be arbitrary. -/
structure Regs (m : Memory) : Prop where
  children : m 221 = (x.N : ℤ)
  sums : m 223 = (x.a.sums : ℤ)
  table : m 224 = (x.a.table : ℤ)
  rank : m 225 = (x.n : ℤ)
  orig : m 226 = (x.orig : ℤ)
  free : m 227 = (x.a.free : ℤ)
  rows : m 228 = (x.a.rows : ℤ)
  mat : m 229 = (x.a.mat : ℤ)
  batch : m 230 = (x.k : ℤ)
  cut : m 251 = (x.cut : ℤ)
  pairs : m 252 = (x.a.qs : ℤ)
  stride : m 254 = (x.stride : ℤ)

/-- Static ports survive the fetch, counter and arithmetic. -/
structure Static (m : Memory) : Prop where
  count : m 100 = (x.k : ℤ)
  sums : m 210 = (x.a.sums : ℤ)
  children : m 211 = (x.N : ℤ)
  src : m 213 = (x.a.free : ℤ)
  zero : m 214 = 0
  table : m 217 = (x.a.table : ℤ)
  mat : m 218 = (x.a.mat : ℤ)
  rank : m 248 = (x.n : ℤ)
  rows : m 249 = (x.a.rows : ℤ)

/-- Arithmetic outputs, including the exact split within the one tape. -/
structure Computed (T : ℕ) (m : Memory) : Prop where
  precision : m 255 = (x.p : ℤ)
  tries : m 212 = ((x.p+2 : ℕ) : ℤ)
  front : m 20 = (x.front T : ℤ)
  back : m 22 = (x.back : ℤ)
  reverse : m 253 = ((x.a.free + x.front T : ℕ) : ℤ)
  tape : TapeRAM.Args m x.a.free (x.length T)
  vec : m 250 = (x.vec T : ℤ)
  dest : m 219 = (x.dst T : ℤ)

structure Output (T : ℕ) (m : Memory) : Prop extends x.Static m, x.Computed T m where
  regs : x.Regs m
  mass : m 204 = (T : ℤ)
  clog : m 21 = (Nat.clog 2 T : ℤ)

end Params

#print axioms headOps
#print axioms finishOps
#print axioms measure
#print axioms text
#print axioms image
#print axioms combined
#print axioms combinedImage
#print axioms ticks
#print axioms Params.W
#print axioms mem_writes

end CVPRelease.LeafPorts
