import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseGramScale
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseOutStream
import RSA.RAM.Lib.Scalar.Normalize

/-! # Rectangular query code and register contract

The outer countdown indexes the product in row-major order. Its remainder
selects a column of the right matrix. Each inner iteration reads one
contiguous left word and one right word at stride n. All working registers
are initialized by the text. Cells 220 through 229 remain available to the
caller throughout the computation.
-/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

/-- Fixed arguments in registers 230 through 235. -/
structure Args (p q r m n : ℕ) (e : ℤ) (s : Memory) : Prop where
  rows : s 230 = (m : ℤ)
  cols : s 231 = (n : ℤ)
  left : s 232 = (p : ℤ)
  right : s 233 = (q : ℤ)
  dest : s 234 = (r : ℤ)
  denom : s 235 = e

def count (m n : ℕ) := 2+2*(m*n)
def scratch := temps ∪ rg 236 3
def writes (r m n : ℕ) := scratch ∪ rg r (count m n)

/-- Both read-only intervals may overlap. The destination may contain arbitrary words. -/
structure Layout (W : Window) (p q r m n : ℕ) : Prop where
  leftHigh : 256 < p
  rightHigh : 256 < q
  destHigh : 256 < r
  leftEnd : p + m*n ≤ W.hi
  rightEnd : q + n*n ≤ W.hi
  destEnd : r + count m n ≤ W.hi
  leftFree : Disjoint (rg p (m*n)) (rg r (count m n))
  rightFree : Disjoint (rg q (n*n)) (rg r (count m n))

structure Input (p q r : ℕ) (e : ℤ) (X : Mat m n) (D : Mat n n) (s : Memory) : Prop where
  args : Args p q r m n e s
  left : TableAt s p X
  right : TableAt s q D

structure Bounds (w : ℕ) (e : ℤ) (X : Mat m n) (D : Mat n n) : Prop where
  pos : 0 < e
  denom : bits e ≤ w
  left : FitsTable w X
  right : FitsTable w D

/-- Includes the dimension words even when the payload is empty. -/
def width (m n w : ℕ) := 2*w + n.size + m.size + 1

def headerOps : Ops :=
  [.const ⟨236, by decide⟩ 1,
   .mul ⟨237, by decide⟩ ⟨230, by decide⟩ ⟨231, by decide⟩,
   .add ⟨238, by decide⟩ ⟨234, by decide⟩ ⟨236, by decide⟩,
   .store ⟨234, by decide⟩ ⟨230, by decide⟩,
   .store ⟨238, by decide⟩ ⟨231, by decide⟩,
   .add ⟨238, by decide⟩ ⟨238, by decide⟩ ⟨236, by decide⟩]

def selectOps : Ops :=
  [.sub ⟨237, by decide⟩ ⟨237, by decide⟩ ⟨236, by decide⟩,
   .emod ⟨28, by decide⟩ ⟨237, by decide⟩ ⟨231, by decide⟩,
   .sub ⟨27, by decide⟩ ⟨237, by decide⟩ ⟨28, by decide⟩,
   .add ⟨27, by decide⟩ ⟨232, by decide⟩ ⟨27, by decide⟩,
   .add ⟨28, by decide⟩ ⟨233, by decide⟩ ⟨28, by decide⟩,
   .const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨231, by decide⟩ ⟨20, by decide⟩,
   .const ⟨22, by decide⟩ 0]

def strideOps : Ops :=
  [.sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .add ⟨23, by decide⟩ ⟨27, by decide⟩ ⟨21, by decide⟩,
   .mul ⟨24, by decide⟩ ⟨21, by decide⟩ ⟨231, by decide⟩,
   .add ⟨24, by decide⟩ ⟨28, by decide⟩ ⟨24, by decide⟩,
   .load ⟨23, by decide⟩ ⟨23, by decide⟩,
   .load ⟨24, by decide⟩ ⟨24, by decide⟩]

def dotBody : Text := .seq (block strideOps) (block MatVec.macOps)
def dotText : Text := .whilePos ⟨21, by decide⟩ dotBody

def copyOps : Ops :=
  [.mul ⟨20, by decide⟩ ⟨22, by decide⟩ ⟨236, by decide⟩,
   .mul ⟨21, by decide⟩ ⟨235, by decide⟩ ⟨236, by decide⟩]
def reduceText : Text := .seq (block copyOps) Scalar.normCore

def putOps : Ops :=
  [.add ⟨23, by decide⟩ ⟨237, by decide⟩ ⟨237, by decide⟩,
   .add ⟨23, by decide⟩ ⟨238, by decide⟩ ⟨23, by decide⟩,
   .add ⟨24, by decide⟩ ⟨23, by decide⟩ ⟨236, by decide⟩,
   .store ⟨23, by decide⟩ ⟨20, by decide⟩,
   .store ⟨24, by decide⟩ ⟨21, by decide⟩]

def body : Text :=
  .seq (block selectOps) (.seq dotText (.seq reduceText (block putOps)))

/-- No code depends on the matrix shape, addresses or values. -/
def queryText : Text := .seq (block headerOps) (.whilePos ⟨237, by decide⟩ body)
def code (pc : ℕ) : Program := fragment ctl (lowered queryText) pc

def dotTicks (n : ℕ) := n*(8+3)+3
def reduceTicks (b : ℕ) := 2 + (22 + 12*b)
def bodyTicks (n b : ℕ) := 8 + (dotTicks n + (reduceTicks b + 5))
def ticks (m n w : ℕ) := 6 + (m*n*(bodyTicks n (width m n w)+3)+3)

theorem ticks_eq (m n w : ℕ) :
    ticks m n w = 9 + m*n*(43 + 11*n + 12*width m n w) := by
  unfold ticks bodyTicks dotTicks reduceTicks
  ring

theorem deterministic : RSA.Machine.Primitives.coinFree (lowered queryText) = true := rfl

theorem size : (lowered queryText).size = 69 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 69 := by rw [code, LinftySVP.Algorithm.Structured.fragment_length, size]

#print axioms queryText
#print axioms code
#print axioms ticks
#print axioms deterministic

end CVPRelease.QueryRAM
