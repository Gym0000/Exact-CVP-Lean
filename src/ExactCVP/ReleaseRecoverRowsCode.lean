import ExactCVP.ReleaseRectangleRate
import ExactCVP.ReleaseTwice

/-! # Fixed returning text for coefficient recovery

The only machine parameters are the seven descriptor words and the three
index registers. Rows and ID ranges are specified independently of the
execution. The width also covers the ID and index operands at stride zero.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, Program → Prog, State → Cpu, run → runRAM
open Edge (ExactRun)

variable {a b c n q w pad : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {m u : Mem} {W : Window}

/-- Base addresses in descriptor order after the dimension. -/
structure Bases where
  x : ℕ
  mid : ℕ
  diff : ℕ
  other : ℕ
  shift : ℕ
  dst : ℕ

/-- Proof data for the physical arrays. The two maps need not agree, even
on equal row numbers. Their codomain enforces all four ID range checks. -/
structure Arrays (n a b q : ℕ) where
  X : Fin q → Coeff n
  mid : Fin a → Fin q × Fin q
  diff : Fin b → Fin q × Fin q

variable {D : Arrays n a b q} {L : Bases}

structure Represents (D : Arrays n a b q) (R : Twice.Tables n a b c) : Prop where
  mid : ∀ i, (D.X (D.mid i).1, D.X (D.mid i).2) = R.midPair i
  diff : ∀ j, (D.X (D.diff j).1, D.X (D.diff j).2) = R.diffPair j

structure Width (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Coeff n) (w : ℕ) : Prop where
  x : ∀ i j, wordBits (D.X i j) ≤ w
  other : ∀ i j, wordBits (R.other i j) ≤ w
  shift : ∀ j, wordBits (h j) ≤ w

structure Region (pad base len : ℕ) : Prop where
  high : 265 ≤ base
  bound : base + len ≤ pad

structure InputRegion (pad base len dst n : ℕ) : Prop extends Region pad base len where
  free : Disjoint (rg base len) (rg dst n)

structure Layout (L : Bases) (pad n a b c q : ℕ) : Prop where
  x : InputRegion pad L.x (q*n) L.dst n
  mid : InputRegion pad L.mid (a*2) L.dst n
  diff : InputRegion pad L.diff (b*2) L.dst n
  separate : Disjoint (rg L.mid (a*2)) (rg L.diff (b*2))
  other : InputRegion pad L.other (c*n) L.dst n
  shift : InputRegion pad L.shift n L.dst n
  dst : Region pad L.dst n

structure Header (L : Bases) (n : ℕ) (m : Mem) : Prop where
  dim : m 258 = (n : ℤ)
  x : m 259 = (L.x : ℤ)
  mid : m 260 = (L.mid : ℤ)
  diff : m 261 = (L.diff : ℤ)
  other : m 262 = (L.other : ℤ)
  shift : m 263 = (L.shift : ℤ)
  dst : m 264 = (L.dst : ℤ)

def IDs (m : Mem) (base : ℕ) (f : Fin a → Fin q × Fin q) : Prop :=
  ∀ i, m (base + i.val*2) = ((f i).1.val : ℤ) ∧ m (base + i.val*2 + 1) = ((f i).2.val : ℤ)

/-- This condition on the original memory does not mention a selected triple. -/
structure Resident (L : Bases) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (m : Mem) : Prop where
  header : Header L n m
  x : Edge.TableAt m L.x D.X
  mid : IDs m L.mid D.mid
  diff : IDs m L.diff D.diff
  other : Edge.TableAt m L.other R.other
  shift : Edge.RowAt m L.shift h

def window (pad q c w : ℕ) : Window := ⟨258, max pad (max q c), w+3, by decide⟩

/-- Each header word is fetched by an indirect load. -/
def headOps : Ops :=
  [.const r[20] 258, .load r[20] r[20], .const r[21] 259, .load r[21] r[21],
   .const r[22] 260, .load r[22] r[22], .const r[23] 261, .load r[23] r[23]]

def tailOps : Ops :=
  [.const r[24] 262, .load r[24] r[24], .const r[25] 263, .load r[25] r[25],
   .const r[26] 264, .load r[26] r[26], .const r[27] 1, .const r[28] 2]

def pairOps (base index left right : Fin 256) : Ops :=
  [.add r[29] index index, .add r[29] base r[29], .load left r[29],
   .add r[29] r[29] r[27], .load right r[29]]

def midOps : Ops := pairOps r[22] r[142] r[30] r[31]
def diffOps : Ops := pairOps r[23] r[143] r[32] r[33]

def scaleOps : Ops :=
  [.mul r[30] r[30] r[20], .add r[30] r[21] r[30],
   .mul r[31] r[31] r[20], .add r[31] r[21] r[31],
   .mul r[32] r[32] r[20], .add r[32] r[21] r[32],
   .mul r[33] r[33] r[20], .add r[33] r[21] r[33],
   .mul r[34] r[144] r[20], .add r[34] r[24] r[34]]

def setup : Text := .seq (.seq (block headOps) (block tailOps))
  (.seq (.seq (block midOps) (block diffOps)) (block scaleOps))

def downOps : Ops := [.sub r[20] r[20] r[27]]

def getOps (ptr dst : Fin 256) : Ops := [.add dst ptr r[20], .load dst dst]

def reads : Text :=
  .seq (.seq (block (getOps r[30] r[40])) (block (getOps r[31] r[41])))
    (.seq (.seq (block (getOps r[32] r[42])) (block (getOps r[33] r[43])))
      (.seq (block (getOps r[34] r[44])) (block (getOps r[25] r[45]))))

def arithmetic : Ops :=
  [.add r[40] r[40] r[41], .add r[40] r[40] r[42], .sub r[40] r[40] r[43],
   .ediv r[40] r[40] r[28], .add r[40] r[40] r[44], .add r[40] r[40] r[45]]

def putOps : Ops := [.add r[46] r[26] r[20], .store r[46] r[40]]

def body : Text := .seq (.seq (block downOps) reads) (.seq (block arithmetic) (block putOps))
def text : Text := .seq setup (.whilePos r[20] body)
def code (pc : ℕ) : Prog := fragment ctl (lowered text) pc

def ticks (n : ℕ) := 36 + (n * (21+3) + 3)

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 62 := rfl
theorem length (pc : ℕ) : (code pc).length = 62 := by rw [code,LinftySVP.Algorithm.Structured.fragment_length,size]

def scratch : Finset ℕ := rg 20 15 ∪ rg 40 7 ∪ {256}
def writes (L : Bases) (n : ℕ) := scratch ∪ rg L.dst n

theorem mem_scratch {i : ℕ} :
    i ∈ scratch ↔ (20 ≤ i ∧ i < 35) ∨ (40 ≤ i ∧ i < 47) ∨ i = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton, or_assoc]

theorem mem_writes {i : ℕ} : i ∈ writes L n ↔
    ((20 ≤ i ∧ i < 35) ∨ (40 ≤ i ∧ i < 47) ∨ i = 256) ∨ L.dst ≤ i ∧ i < L.dst + n := by
  rw [writes,Finset.mem_union,mem_scratch,mem_rg]

#print axioms text
#print axioms code
#print axioms ticks
#print axioms clean
#print axioms size

end CVPRelease.RecoverRows
