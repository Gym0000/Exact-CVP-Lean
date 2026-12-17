import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseMoveCount
import ExactCVP.ReleaseMoveStream
import ExactCVP.ReleaseSetupCounters

/-!
# Integer formulas and the physical calling convention for the grid

The two powers are constructed by doubling. The second power cancels a
factor of the incoming movement count exactly, even at depth zero.
The memory window is used only to price instructions.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

variable {m n o H : ℕ} {c : Schedule} {s v : Memory}

def height (A : Basis m n) := Moves.height A (Moves.gridExponent A)

def shift (c : Schedule) (n : ℕ) := 132 * (hot c n - cold c n)

theorem nested (c : Schedule) (n : ℕ) :
    cold c n ≤ labels c n ∧ labels c n ≤ hot c n ∧ hot c n ≤ n :=
  ⟨Nat.div_le_self .., Nat.div_le_self .., MoveCount.hot_le c n⟩

theorem shift_le (c : Schedule) (n : ℕ) : shift c n ≤ 132*n := by
  have := nested c n
  unfold shift
  omega

theorem factorization (c : Schedule) (n H : ℕ) :
    Moves.repetitions H (hot c n) 4 =
      Moves.repetitions H (cold c n) 4 * 2 ^ shift c n := by
  have ex : 132*hot c n+1 = (132*cold c n+1) + shift c n := by
    have := nested c n
    unfold shift
    omega
  rw [MoveCount.count_eq, MoveCount.count_eq, MoveCount.factor, MoveCount.factor,
    Nat.pow_eq, Nat.pow_eq, ex, pow_add]
  ac_rfl

theorem quotient (c : Schedule) (n H : ℕ) :
    Moves.repetitions H (hot c n) 4 / 2 ^ shift c n =
      Moves.repetitions H (cold c n) 4 := by
  rw [factorization, Nat.mul_div_cancel _ (by positivity)]

theorem pair_count (c : Schedule) (n : ℕ) :
    GridSolve.blockSize c n * 4 = 128 * 2 ^ labels c n := by
  rw [GridSolve.blockSize, Nat.pow_eq, Nat.mul_right_comm]

theorem forest_count (n : ℕ) : ForestInput.count n 4 = 32 * (n+6) := rfl

/-- Only the five raw words belong to the calling convention. -/
structure Input (c : Schedule) (n H o : ℕ) (s : Memory) : Prop where
  rank : s 240 = (n : ℤ)
  divisor : s 251 = (c.q : ℤ)
  level : s 231 = (H : ℤ)
  total : s 105 = (Moves.repetitions H (hot c n) 4 : ℤ)
  base : s 224 = (o : ℤ)

/-- The eight consecutive outputs are independent of all incoming scratch. -/
structure Counters (c : Schedule) (n H : ℕ) (v : Memory) : Prop where
  upper : v 120 = (hot c n : ℤ)
  lower : v 121 = (cold c n : ℤ)
  tags : v 122 = (labels c n : ℤ)
  hotTable : v 123 = (table n : ℤ)
  coldTable : v 124 = ((n - labels c n : ℕ) : ℤ)
  trials : v 125 = ((GridSolve.blockSize c n * 4 : ℕ) : ℤ)
  forest : v 126 = (ForestInput.count n 4 : ℤ)
  shorter : v 127 = (Moves.repetitions H (cold c n) 4 : ℤ)

structure Result (c : Schedule) (n H o : ℕ) (v : Memory) : Prop where
  input : Input c n H o v
  counters : Counters c n H v

/-- No indirect operations. The compiler reserves 256 for unconditional jumps. -/
def writes : Finset ℕ := {120,121,122,123,124,125,126,127,128,129,130,256}

theorem mem_writes {a : ℕ} : a ∈ writes ↔ (120 ≤ a ∧ a ≤ 130) ∨ a = 256 := by
  simp only [writes, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem Input.keep (h : Input c n H o s) (fr : SameOutside writes s v) :
    Input c n H o v :=
  ⟨(fr 240 (by decide)).trans h.rank, (fr 251 (by decide)).trans h.divisor,
    (fr 231 (by decide)).trans h.level, (fr 105 (by decide)).trans h.total,
    (fr 224 (by decide)).trans h.base⟩

def depthOps : Ops :=
  [.ediv r[120] r[240] r[251], .const r[128] 100000,
   .ediv r[122] r[120] r[128], .ediv r[121] r[122] r[128],
   .sub r[124] r[240] r[122]]

def tableOps : Ops :=
  [.const r[128] 59, .mul r[123] r[128] r[240], .const r[128] 99,
   .add r[123] r[123] r[128], .const r[128] 100, .ediv r[123] r[123] r[128],
   .const r[128] 6, .add r[126] r[240] r[128], .const r[128] 32,
   .mul r[126] r[128] r[126]]

def seedOps : Ops := [.const r[128] 1, .mul r[129] r[122] r[128]]

def doubleOps : Ops := [.sub r[129] r[129] r[128], .add r[130] r[130] r[130]]

def power : Text :=
  .seq (block [.const r[130] 1]) (.whilePos r[129] (block doubleOps))

def bridgeOps : Ops :=
  [.const r[128] 128, .mul r[125] r[128] r[130], .sub r[129] r[120] r[121],
   .const r[128] 132, .mul r[129] r[128] r[129], .const r[128] 1]

def divideOps : Ops := [.ediv r[127] r[105] r[130]]

def prepare : Text := .seq (block depthOps) (.seq (block tableOps) (block seedOps))
def powers : Text := .seq power (.seq (block bridgeOps) (.seq power (block divideOps)))
def text : Text := .seq prepare powers
def code (pc : ℕ) : Program := GridRAM.image text pc

theorem text_size : (lowered text).size = 40 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 40 := by
  rw [code, GridRAM.image, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem clean : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem direct (pc : ℕ) : (code pc).all GridRAM.direct = true := rfl
theorem regular : GridRAM.Regular text := ⟨fun _ => rfl, rfl⟩

/-- Exact execution time in machine steps, counting both failed guards. -/
def ticks (c : Schedule) (n : ℕ) := 32 + 5 * (labels c n + shift c n)

theorem ticks_le (c : Schedule) (n : ℕ) : ticks c n ≤ 32 + 665*n := by
  have := nested c n
  have := shift_le c n
  unfold ticks
  omega

def width (n H qBits : ℕ) := 4*H + 132*n + qBits + 100
def window (b : ℕ) : Window := ⟨258, 258, b, by decide⟩
def account (c : Schedule) (n H : ℕ) := window (width n H c.q.size)

theorem window_fits (b : ℕ) : b ≤ ((window b).env 0).width := by
  simp [Window.env, window]
  omega

#print axioms text
#print axioms code
#print axioms quotient
#print axioms regular
#print axioms ticks_le

end CVPRelease.GridArgs
