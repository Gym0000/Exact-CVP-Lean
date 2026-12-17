import ExactCVP.ReleaseRepresent
import ExactCVP.ReleaseTrimRAM

/-! # Fixed returning code for parity reduction followed by checked trimming -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

/-- Keep the dense row descriptor in 211 and 214 while reusing the gather
registers. The first gather already installed the stream and its count. -/
def scoreOps : Ops :=
  [.const r[23] 1, .mul r[211] r[219] r[23], .mul r[214] r[217] r[23],
   .mul r[218] r[212] r[23], .const r[219] 1, .mul r[217] r[245] r[23]]

/-- Consume the stream length and compact score pointer before reusing 217.
Copy the signed numerator and positive denominator without normalization. -/
def trimOps : Ops :=
  [.const r[23] 1, .mul r[200] r[240] r[23], .mul r[201] r[241] r[23],
   .mul r[202] r[242] r[23], .mul r[203] r[243] r[23], .mul r[204] r[244] r[23],
   .mul r[215] r[22] r[23], .mul r[216] r[217] r[23],
   .mul r[217] r[246] r[23], .mul r[218] r[247] r[23]]

def gatherText : Text := .seq (block scoreOps) DistinctRows.gather
def scoredText : Text := .seq Represent.text gatherText
def finishText : Text := .seq (block trimOps) TrimRAM.trimText
def text : Text := .seq scoredText finishText
def program (pc : ℕ) : Prog := codeAt ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem gather_size : (lowered gatherText).size = 32 := rfl
theorem scored_size : (lowered scoredText).size = 227 := rfl
theorem finish_size : (lowered finishText).size = 93 := rfl
theorem size : (lowered text).size = 320 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 320 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def scoreRegs : Finset ℕ := {23, 211, 214, 218, 219, 217}
def trimRegs : Finset ℕ := {23, 200, 201, 202, 203, 204, 215, 216, 217, 218}

/-- Eight protected words augment the ordinary Represent descriptor. -/
structure Saved (c : Params) (dst : ℕ) (s : Mem) : Prop where
  a : s 240 = (c.a : ℤ)
  d : s 241 = (c.d : ℤ)
  e : s 242 = c.e
  b : s 243 = c.b
  q : s 244 = c.q
  scores : s 245 = (c.scores : ℤ)
  ids : s 246 = (c.ids : ℤ)
  dest : s 247 = (dst : ℤ)

variable {m n : ℕ}

structure Input (B : Bases) (c : Params) (dst : ℕ) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) (s : Mem) : Prop where
  original : Represent.Input B X V xs s
  saved : Saved c dst s

/-- Reserved high addresses of the original call, including all three
dictionary capacities. Only the observed keys are ever written. -/
def earlier (B : Bases) (u m n : ℕ) :=
  Represent.sources B u m n ∪ Represent.scratch B u n ∪ rg B.dest (u*n)

def spare (c : Params) (dst u n : ℕ) :=
  rg c.scores u ∪ rg c.ids u ∪ rg dst (u*n)

/-- The new buffers each have space for at most the original row count.
All endpoints are exclusive. No array contents are specified here. -/
structure Layout (W : Window) (B : Bases) (c : Params) (dst u m n : ℕ) : Prop where
  original : Represent.Layout W B u m n
  split : TrimRAM.Separated c B.dest dst u n
  free : Disjoint (earlier B u m n) (spare c dst u n)
  scoreEnd : c.scores + u ≤ W.hi
  idsEnd : c.ids + u ≤ W.hi
  destEnd : dst + u*n ≤ W.hi

def margin (c : Params) : ℚ := (c.b : ℚ) / c.q

def payloadWidth (c : Params) (w m n : ℕ) :=
  ScoreRAM.scoreWidth w m n + c.e.natAbs.size + c.b.natAbs.size + c.q.natAbs.size

def width (c : Params) (w m n : ℕ) :=
  c.exp + 3 * payloadWidth c w m n + n.size + 10

def gatherTicks (k : ℕ) := 6 + DistinctRows.gatherTicks k 1
def scoredTicks (u m n k : ℕ) := Represent.ticksFor u m n k + gatherTicks k
def finishTicks {k : ℕ} (c : Params) (f : Fin k → ℤ) (n : ℕ) := 10 + TrimRAM.ticks c f n

def gatherWrites (c : Params) (k : ℕ) := scoreRegs ∪ DistinctRows.gatherWrites c.scores k 1
noncomputable def scoredWrites (B : Bases) (c : Params) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) := Represent.writes B X V xs ∪ gatherWrites c (ids X V xs).length
def finishWrites {k : ℕ} (c : Params) (dst : ℕ) (f : Fin k → ℤ) (n : ℕ) :=
  trimRegs ∪ TrimRAM.footprint c f dst n

/-- A view of the original score array as rows of stride one. -/
noncomputable def column (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) : IntTable xs.length 1 :=
  fun i _ => ScoreRAM.score X V (xs.get i)

noncomputable def values (X : IntTable m n) (V : Fin m → ℤ) (ys : List (Coeff n)) :=
  ScoreRAM.scores X V ys.get

def answer (c : Params) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n)) :=
  CleanList.checked c.a c.d (CleanList.trim A t (margin c) (representatives A t xs))

noncomputable def writes (B : Bases) (c : Params) (dst : ℕ) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) :=
  scoredWrites B c X V xs ∪ finishWrites c dst (values X V (representatives A t xs)) n

#print axioms scoreOps
#print axioms trimOps
#print axioms text
#print axioms program
#print axioms width
#print axioms answer
#print axioms clean
#print axioms program_length

end CVPRelease.CleanJoint
