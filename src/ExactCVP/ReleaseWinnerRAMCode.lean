import ExactCVP.ReleaseWinners
import ExactCVP.ReleaseSlots
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseEdge

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, bits → bitCount
open LinftySVP.Algorithm.Structured renaming fragment → codeAt

/-! # Three forward passes over occurrence IDs

The loop counter runs down in 21 while the original ID runs up in 20.
Register 23 holds one. All memory addressing uses ordinary integer addition.
The only conditional bodies are positive loops whose body zeroes its guard.
-/

def startOps : Ops := [.const r[20] 0, .add r[21] r[210] r[20], .const r[23] 1]

def sweep (body : Text) : Text :=
  .seq (block startOps) (.whilePos r[21] (.seq body (block Radix.nextOps)))

def keyOps : Ops := [.add r[24] r[211] r[20], .load r[24] r[24]]

def clearOps : Ops :=
  [.const r[25] 0, .add r[26] r[213] r[24], .store r[26] r[25]]

/-- Save the old stamp in 27 before stamping the row. Initially allow replacement. -/
def stampOps : Ops :=
  [.add r[25] r[212] r[20], .load r[25] r[25],
   .add r[26] r[213] r[24], .load r[27] r[26],
   .add r[28] r[20] r[23], .store r[26] r[28], .const r[29] 1]

/-- A nonzero stamp certifies that the score at this address is initialized. -/
def compareOps : Ops :=
  [.add r[30] r[215] r[24], .load r[30] r[30],
   .sub r[29] r[30] r[25], .const r[27] 0]

def replaceOps : Ops :=
  [.add r[30] r[214] r[24], .store r[30] r[20],
   .add r[30] r[215] r[24], .store r[30] r[25], .const r[29] 0]

/-- The final stamp is at least i+1. The guard 1 + (i+1 - stamp) is
positive precisely at the final occurrence, even for ID zero. -/
def testOps : Ops :=
  [.add r[26] r[213] r[24], .load r[26] r[26],
   .add r[27] r[20] r[23], .sub r[27] r[27] r[26], .add r[27] r[27] r[23]]

def emitOps : Ops :=
  [.add r[25] r[214] r[24], .load r[25] r[25],
   .add r[26] r[216] r[220], .store r[26] r[25],
   .add r[220] r[220] r[23], .const r[27] 0]

def resetOps : Ops := [.const r[220] 0]

def clearRow : Text := .seq (block keyOps) (block clearOps)
def compareOld : Text := .whilePos r[27] (block compareOps)
def replaceBest : Text := .whilePos r[29] (block replaceOps)
def updateRow : Text :=
  .seq (block keyOps) (.seq (block stampOps) (.seq compareOld replaceBest))
def emitRow : Text :=
  .seq (block keyOps) (.seq (block testOps) (.whilePos r[27] (block emitOps)))

def clear : Text := sweep clearRow
def select : Text := sweep updateRow
def collect : Text := .seq (block resetOps) (sweep emitRow)

/-- Returning fixed code, independent of all lengths, bases and data. -/
def winnerRAM : Text := .seq clear (.seq select collect)
def program (pc : ℕ) : Prog := codeAt ctl (lowered winnerRAM) pc

theorem clean : coinFree (lowered winnerRAM) = true := rfl
theorem size : (lowered winnerRAM).size = 82 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 82 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def sweepTicks (u t : ℕ) := 3 + (u*((t+2)+3)+3)
def ticks (u : ℕ) := 69*u + 19

theorem ticks_eq (u : ℕ) :
    ticks u = sweepTicks u 5 + (sweepTicks u 30 + (1 + sweepTicks u 19)) := by
  unfold ticks sweepTicks
  omega

/-- Caller-provided bases in register order, starting at register 211. -/
structure Bases where
  keys : ℕ
  scores : ℕ
  last : ℕ
  winner : ℕ
  best : ℕ
  out : ℕ

def tables (B : Bases) (K : ℕ) := rg B.last K ∪ rg B.winner K ∪ rg B.best K
def buffers (B : Bases) (u K : ℕ) := tables B K ∪ rg B.out u

/-- All endpoints are exclusive. The two immutable arrays may overlap. -/
structure Layout (W : Window) (B : Bases) (u K : ℕ) : Prop where
  keys : Area W B.keys u
  scores : Area W B.scores u
  last : Area W B.last K
  winner : Area W B.winner K
  best : Area W B.best K
  out : Area W B.out u
  lw : apart B.last K B.winner K
  lb : apart B.last K B.best K
  wb : apart B.winner K B.best K
  dest : Disjoint (tables B K) (rg B.out u)
  keysFree : Disjoint (rg B.keys u) (buffers B u K)
  scoresFree : Disjoint (rg B.scores u) (buffers B u K)

structure Args (m : Mem) (B : Bases) (u : ℕ) : Prop where
  rows : m 210 = (u : ℤ)
  keys : m 211 = (B.keys : ℤ)
  scores : m 212 = (B.scores : ℤ)
  last : m 213 = (B.last : ℤ)
  winner : m 214 = (B.winner : ℤ)
  best : m 215 = (B.best : ℤ)
  out : m 216 = (B.out : ℤ)

variable {u : ℕ}

structure Input (B : Bases) (key : Fin u → ℕ) (score : Fin u → ℤ) (m : Mem) : Prop where
  args : Args m B u
  keys : ∀ i, m (B.keys+i.val) = (key i : ℤ)
  scores : ∀ i, m (B.scores+i.val) = score i

structure Fits (K w : ℕ) (key : Fin u → ℕ) (score : Fin u → ℤ) : Prop where
  keyLt : ∀ i, key i < K
  width : ∀ i, bitCount (score i) ≤ w

#print axioms winnerRAM
#print axioms program
#print axioms ticks
#print axioms program_length

end CVPRelease.WinnerRAM
