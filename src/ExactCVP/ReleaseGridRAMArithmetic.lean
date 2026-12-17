import ExactCVP.ReleaseGridRAMScan

/-! # Arithmetic circuit for the exponent, height, length and two multipliers -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory} {m n g : ℕ}

def denomOps : Ops :=
  [.const r[37] 1, .mul r[25] r[24] r[37], .mul r[26] r[213] r[25],
   .const r[22] 2, .add r[26] r[22] r[26], .mul r[26] r[210] r[26],
   .add r[26] r[37] r[26], .add r[27] r[26] r[213]]

def heightOps : Ops :=
  [.add r[28] r[210] r[25], .add r[20] r[22] r[213],
   .add r[28] r[20] r[28], .add r[28] r[27] r[28],
   .mul r[21] r[22] r[213], .mul r[30] r[21] r[28],
   .add r[29] r[30] r[37], .mul r[20] r[27] r[37], .const r[24] 1]

def squareOps : Ops :=
  [.add r[31] r[21] r[37], .mul r[31] r[31] r[31], .mul r[32] r[24] r[24]]

def denWrites : Finset ℕ := {22,25,26,27,37}
def heightWrites : Finset ℕ := {20,21,24,28,29,30}

structure Exponents (m n g : ℕ) (s : Memory) : Prop where
  one : s 37 = 1
  two : s 22 = 2
  size : s 25 = (g : ℤ)
  denom : s 26 = (Grid.denomBits m n g : ℤ)
  exp : s 27 = (exponent m n g : ℤ)

structure Dimensions (m n g : ℕ) (s : Memory) : Prop where
  height : s 28 = (Grid.matrixHeight m n g : ℤ)
  length : s 29 = (count m n g : ℤ)
  transitions : s 30 = (last m n g : ℤ)
  power : s 20 = (exponent m n g : ℤ)
  twice : s 21 = ((2*n : ℕ) : ℤ)
  unit : s 24 = 1

theorem nat_fit {a : ℕ} (ha : a ≤ (W.env 0).width) : bits (a : ℤ) ≤ (W.env 0).width :=
  (Setup.size_self a).trans ha

theorem denom_run (room : 256 < W.hi) (fit : wordBound m n g ≤ (W.env 0).width)
    (rows : s 210 = (m : ℤ)) (cols : s 213 = (n : ℤ)) (size : s 24 = (g : ℤ)) :
    Runs W (block denomOps) s 8 denWrites (Exponents m n g) := by
  unfold wordBound Grid.matrixHeight Grid.height Grid.denomBits at fit
  have wm := Setup.size_self m
  have wn := Setup.size_self n
  have wg := Setup.size_self g
  have p := nat_fit (by omega : n*g ≤ (W.env 0).width)
  have q := nat_fit (by omega : 2+n*g ≤ (W.env 0).width)
  have r := nat_fit (by omega : m*(2+n*g) ≤ (W.env 0).width)
  have t := nat_fit (by omega : 1+m*(2+n*g) ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at p q r t
  refine Runs.block denomOps ?_ ?_ ?_
  · simp [denomOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rows, cols, size, p, q, r, t,
      addressBits, FasterSVP.RAM.bitsN, show bits (1:ℤ) = 1 from rfl, show bits (2:ℤ) = 2 from rfl]
    omega
  · simp [denomOps, writesIn, Named.Op.lower, writeAddress, denWrites]
  · constructor <;> simp [denomOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      rows, cols, size, exponent, Grid.denomBits]

theorem height_run (room : 256 < W.hi) (fit : wordBound m n g ≤ (W.env 0).width)
    (rows : s 210 = (m : ℤ)) (cols : s 213 = (n : ℤ)) (h : Exponents m n g s) :
    Runs W (block heightOps) s 9 heightWrites (Dimensions m n g) := by
  unfold wordBound count at fit
  have wm := Setup.size_self m
  have wn := Setup.size_self n
  have wg := Setup.size_self g
  have we := Setup.size_self (exponent m n g)
  have he : exponent m n g ≤ Grid.matrixHeight m n g := Nat.le_add_right _ _
  have a := nat_fit (by omega : m+g ≤ (W.env 0).width)
  have b := nat_fit (by omega : 2+n ≤ (W.env 0).width)
  have c := nat_fit (by omega : 2+n+(m+g) ≤ (W.env 0).width)
  have d := nat_fit (by omega : Grid.matrixHeight m n g ≤ (W.env 0).width)
  have e := nat_fit (by omega : 2*n ≤ (W.env 0).width)
  have f := nat_fit (by omega : last m n g ≤ (W.env 0).width)
  change bits ((exponent m n g + (2+n+(m+g)) : ℕ) : ℤ) ≤ _ at d
  change bits ((2*n*(exponent m n g + (2+n+(m+g))) : ℕ) : ℤ) ≤ _ at f
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at a b c d e f
  refine Runs.block heightOps ?_ ?_ ?_
  · simp [heightOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rows, cols, h.size, h.one, h.two, h.exp,
      a, b, c, d, e, f, addressBits, FasterSVP.RAM.bitsN, show bits (1:ℤ) = 1 from rfl,
      show bits (2:ℤ) = 2 from rfl]
    omega
  · simp [heightOps, writesIn, Named.Op.lower, writeAddress, heightWrites]
  · constructor <;> simp [heightOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      rows, cols, h.size, h.one, h.two, h.exp, count, last, Grid.steps, Grid.matrixHeight,
      Grid.height, exponent]

theorem square_run (room : 256 < W.hi) (fit : 2*n+1 ≤ (W.env 0).width)
    (one : s 37 = 1) (twice : s 21 = ((2*n : ℕ) : ℤ)) (den : s 24 = ((max 1 (2*n) : ℕ) : ℤ)) :
    Runs W (block squareOps) s 3 {31,32}
      (fun u => u 31 = ((ratio n).1 : ℤ) ∧ u 32 = ((ratio n).2 : ℤ)) := by
  have w := nat_fit (by omega : 2*n ≤ (W.env 0).width)
  have b := nat_fit fit
  have c := nat_fit (by omega : max 1 (2*n) ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_max] at w b c
  refine Runs.block squareOps ?_ ?_ ?_
  · simp [squareOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, one, twice, den, w, b, c, show bits (1:ℤ) = 1 from rfl]
    omega
  · simp [squareOps, writesIn, Named.Op.lower, writeAddress]
  · simp [squareOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, one, twice, den,
      ratio_eq]

end CVPRelease.GridRAM
