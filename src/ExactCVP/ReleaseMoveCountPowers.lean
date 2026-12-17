import ExactCVP.ReleaseMoveCountHeight

/-! # Paid binary lengths and the two variable powers in the trial count -/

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

variable {W : Window} {s : Memory} {H n : ℕ}

def bins (H : ℕ) := Nat.pow 2 (Moves.bits H)
def factor (d : ℕ) := Nat.pow 2 (132*d+1)

theorem digits_le (H : ℕ) : Moves.bits H ≤ H := by
  rw [Moves.bits_eq]
  exact Setup.size_self H

theorem bins_size (H : ℕ) : (bins H).size ≤ H+1 := by
  rw [bins, Nat.pow_eq, Nat.size_pow]
  exact Nat.succ_le_succ (digits_le H)

theorem factor_size (d : ℕ) : (factor d).size = 132*d+2 := by
  rw [factor, Nat.pow_eq, Nat.size_pow]

def seedOps : Ops := [.const r[36] 1, .mul r[20] r[231] r[36]]
def digitOps : Ops := [.mul r[236] r[21] r[36], .mul r[20] r[21] r[36]]
def scaleOps : Ops :=
  [.mul r[233] r[21] r[36], .ediv r[235] r[213] r[214],
   .const r[22] 132, .mul r[20] r[22] r[235], .add r[20] r[20] r[36]]

def digitText : Text := .seq (block seedOps) Setup.sizeText
def binText : Text := .seq digitText (.seq (block digitOps) Setup.powText)
def scaleText : Text := .seq (block scaleOps) Setup.powText
def powers : Text := .seq binText scaleText

def digitWrites := ({20,36} : Finset ℕ) ∪ Setup.loopWrites
def binWrites := digitWrites ∪ (({20,236} : Finset ℕ) ∪ Setup.loopWrites)
def scaleWrites := ({20,22,233,235} : Finset ℕ) ∪ Setup.loopWrites
def powerWrites := binWrites ∪ scaleWrites

theorem digit_run (room : 256 < W.hi) (fit : H+2 ≤ (W.env 0).width)
    (val : s 231 = (H : ℤ)) :
    Runs W digitText s (7*H+6) digitWrites (fun v => v 21 = (Moves.bits H : ℤ) ∧ v 36 = 1) := by
  have a := Setup.size_self H
  have start : Runs W (block seedOps) s 2 {20,36}
      (fun v => v 20 = (H : ℤ) ∧ v 36 = 1) := by
    refine Runs.block seedOps ?_ ?_ ?_
    · simp [seedOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, val, addressBits, FasterSVP.RAM.bitsN,
        show bits (1:ℤ) = 1 from rfl]
      omega
    · simp [seedOps, writesIn, Named.Op.lower, writeAddress]
    · simp [seedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, val]
  have path := start.seq fun _ _ h =>
    (Setup.size_run room (by omega) (by omega : H.size ≤ (W.env 0).width) h.1).result
      fun _ f size => And.intro size ((f 36 (by decide)).trans h.2)
  rw [Moves.bits_eq]
  exact path.mono (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

theorem bin_run (room : 256 < W.hi) (fit : H+2 ≤ (W.env 0).width)
    (val : s 231 = (H : ℤ)) :
    Runs W binText s (13*H+12) binWrites
      (fun v => v 21 = (bins H : ℤ) ∧ v 236 = (Moves.bits H : ℤ) ∧ v 36 = 1) := by
  have a := digits_le H
  have b := Setup.size_self (Moves.bits H)
  have shift : ∀ v : Memory, v 21 = (Moves.bits H : ℤ) → v 36 = 1 →
      Runs W (block digitOps) v 2 {20,236}
        (fun u => u 20 = (Moves.bits H : ℤ) ∧ u 236 = (Moves.bits H : ℤ)) := by
    intro v len one
    refine Runs.block digitOps ?_ ?_ ?_
    · simp [digitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, len, one, addressBits, FasterSVP.RAM.bitsN,
        show bits (1:ℤ) = 1 from rfl]
      omega
    · simp [digitOps, writesIn, Named.Op.lower, writeAddress]
    · simp [digitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, len, one]
  have path := (digit_run room fit val).seq fun v _ h =>
    (shift v h.1 h.2).seq fun _ f k =>
      (Setup.pow_run room (by omega) (by omega : Moves.bits H+1 ≤ (W.env 0).width) k.1).result
        fun _ g pow => And.intro pow (And.intro ((g 236 (by decide)).trans k.2)
          ((g 36 (by decide)).trans ((f 36 (by decide)).trans h.2)))
  exact path.mono (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

theorem scale_block (c : Schedule) (room : 256 < W.hi)
    (fit : H+132*n+c.q.size+10 ≤ (W.env 0).width)
    (col : s 213 = (n : ℤ)) (divisor : s 214 = (c.q : ℤ))
    (val : s 21 = (bins H : ℤ)) (one : s 36 = 1) :
    Runs W (block scaleOps) s 5 {20,22,233,235}
      (fun v => v 233 = (bins H : ℤ) ∧ v 235 = (hot c n : ℤ) ∧
        v 20 = ((132*hot c n+1 : ℕ) : ℤ)) := by
  have a := bins_size H
  have b := Setup.size_self n
  have d := hot_le c n
  have e := GridRAM.nat_fit (by omega : hot c n ≤ (W.env 0).width)
  have f := GridRAM.nat_fit (by omega : 132*hot c n ≤ (W.env 0).width)
  simp only [hot, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ediv] at e f
  refine Runs.block scaleOps ?_ ?_ ?_
  · simp [scaleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, col, divisor, val, one, e, f,
      addressBits, FasterSVP.RAM.bitsN, show bits (1:ℤ) = 1 from rfl,
      show bits (132:ℤ) = 8 by decide +kernel]
    omega
  · simp [scaleOps, writesIn, Named.Op.lower, writeAddress]
  · simp [scaleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      col, divisor, val, one, hot, Int.natCast_ediv]

structure Powers (H d : ℕ) (s : Memory) : Prop where
  digits : s 236 = (Moves.bits H : ℤ)
  bin : s 233 = (bins H : ℤ)
  depth : s 235 = (d : ℤ)
  multiplier : s 21 = (factor d : ℤ)
  one : s 36 = 1

/-- The first doubling loop has exactly bits(H) iterations. The second has
132 times the quotient plus one. Division agrees even at a zero divisor. -/
theorem powers_run (c : Schedule) (room : 256 < W.hi)
    (fit : H+132*n+c.q.size+10 ≤ (W.env 0).width)
    (col : s 213 = (n : ℤ)) (divisor : s 214 = (c.q : ℤ)) (val : s 231 = (H : ℤ)) :
    Runs W powers s (13*H+792*n+27) powerWrites (Powers H (hot c n)) := by
  have a := hot_le c n
  have wide : 132*hot c n+1+1 ≤ (W.env 0).width := by omega
  have path := (bin_run room (by omega : H+2 ≤ (W.env 0).width) val).seq fun _ f h =>
    (scale_block c room fit ((f 213 (by decide)).trans col)
      ((f 214 (by decide)).trans divisor) h.1 h.2.2).seq fun _ g k =>
        (Setup.pow_run room (by omega) wide k.2.2).result fun v r pow =>
          show Powers H (hot c n) v from
            ⟨(r 236 (by decide)).trans ((g 236 (by decide)).trans h.2.1),
              (r 233 (by decide)).trans k.1, (r 235 (by decide)).trans k.2.1, pow,
              (r 36 (by decide)).trans ((g 36 (by decide)).trans h.2.2)⟩
  exact path.mono (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

#print axioms bins
#print axioms factor
#print axioms powers
#print axioms powers_run

end CVPRelease.MoveCount
