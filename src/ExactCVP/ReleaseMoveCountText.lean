import ExactCVP.ReleaseMoveCountProduct

/-! # Fixed returning text, register interface and physical footprint -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (Traffic Args dest)
variable {W : Window} {s v : Memory} {m n p w : ℕ} {A : Basis m n} {c : Schedule}

/-- Only two input registers. Both dimensions are fetched from the array. -/
structure Input (A : Basis m n) (c : Schedule) (p : ℕ) (s : Memory) : Prop where
  base : s 209 = (p : ℤ)
  divisor : s 214 = (c.q : ℤ)
  data : WordsAt s p (Spec.basisFields A)

/-- The three live inputs to the upcoming dynamic MoveOne loop. -/
structure MoveOne (u H k : ℕ) (s : Memory) : Prop where
  exponent : s 230 = (u : ℤ)
  height : s 231 = (H : ℤ)
  remaining : s 232 = (k : ℤ)

structure Arithmetic (A : Basis m n) (c : Schedule) (s : Memory) : Prop where
  lengths : Lengths A s
  heights : Heights A s
  counts : Counts (Moves.height A (Moves.gridExponent A)) (hot c n) s

structure Result (A : Basis m n) (c : Schedule) (p : ℕ) (s : Memory) : Prop where
  input : Input A c p s
  descriptor : Args m n (p+2) (dest m n p) s
  sum : s 35 = (magnitude (fields A) : ℤ)
  arithmetic : Arithmetic A c s

theorem Result.moveOne (h : Result A c p s) :
    let u := Moves.gridExponent A
    let H := Moves.height A u
    MoveOne u H (Moves.repetitions H (hot c n) 4) s :=
  ⟨h.arithmetic.heights.exponent, h.arithmetic.heights.height, h.arithmetic.counts.remaining⟩

def readText : Text := .seq (block GridRAM.descriptorOps) scan
def arithmetic : Text := .seq lengthText (.seq heightText countText)
def text : Text := .seq readText arithmetic

/-- Placement changes only branch destinations. -/
def code (pc : ℕ) : Program := GridRAM.image text pc

def readWrites := GridRAM.descriptorWrites ∪ scanWrites
def arithmeticWrites := lengthWrites ∪ (heightWrites ∪ countWrites)
def writes := readWrites ∪ arithmeticWrites

theorem read_size : (lowered readText).size = 49 := rfl
theorem arithmetic_size : (lowered arithmetic).size = 106 := rfl
theorem text_size : (lowered text).size = 155 := rfl
theorem clean : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem regular : GridRAM.Regular text :=
  GridRAM.Regular.seq (t := readText) (v := arithmetic) ⟨fun _ => rfl, rfl⟩ ⟨fun _ => rfl, rfl⟩

theorem mem_writes {a : ℕ} : a ∈ writes ↔
    (20 ≤ a ∧ a ≤ 30) ∨ (33 ≤ a ∧ a ≤ 37) ∨ (210 ≤ a ∧ a ≤ 213) ∨
    (230 ≤ a ∧ a ≤ 238) ∨ a = 256 := by
  simp only [writes, readWrites, GridRAM.descriptorWrites, scanWrites, GridRAM.mem_scan,
    arithmeticWrites, lengthWrites, dimensionWrites, heightWrites, GridRAM.shapeWrites,
    GridRAM.denWrites, GridRAM.heightWrites, countWrites, powerWrites, binWrites, digitWrites,
    scaleWrites, Setup.loopWrites, productWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem writes_card : writes.card = 30 := by decide +kernel

theorem Input.keep (h : Input A c p s) (high : 257 < p) (fr : SameOutside writes s v) :
    Input A c p v := by
  refine ⟨(fr 209 (by decide)).trans h.base, (fr 214 (by decide)).trans h.divisor,
    wordsAt_frame h.data fr ?_⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rw [mem_writes] at ha
  rw [mem_rg] at hb
  omega

theorem preserve (fr : SameOutside writes s v) (a : ℕ) (lo : 240 ≤ a) (hi : a ≤ 255) :
    v a = s a := fr a (by rw [mem_writes]; omega)

def arithmeticTicks (m n w : ℕ) := lengthTicks m n + (26 + (13*hBound m n w+792*n+38))
def ticks (m n w : ℕ) := (8+scanTicks m n w) + arithmeticTicks m n w

/-- A window prices the execution. Its bounds are never loaded into the machine. -/
def window (m n w qlen p : ℕ) : Window :=
  ⟨258, dest m n p, wordBudget m n w qlen, by decide⟩

def schedule (A : Basis m n) (p : ℕ) : List Chunks.Access :=
  [.read p m, .read (p+1) n] ++ GridRAM.reads (p+2) (fields A)

#print axioms text
#print axioms code
#print axioms ticks
#print axioms window
#print axioms schedule
#print axioms regular
#print axioms mem_writes
#print axioms Result.moveOne

end CVPRelease.MoveCount
