import ExactCVP.ReleaseMoveCountPowers

/-! # Binary multiplication of the trial count and its word bound -/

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

variable {W : Window} {s : Memory} {H n d : ℕ}

/-- Register 232 is the initial remaining-iterations register of MoveOne.
Only the fixed multiplier and additive offsets occur as literals. -/
def productOps : Ops :=
  [.mul r[234] r[21] r[36], .const r[22] 17, .add r[20] r[231] r[22],
   .const r[22] 9437184, .mul r[20] r[22] r[20], .mul r[23] r[233] r[233],
   .mul r[20] r[20] r[23], .mul r[20] r[20] r[234], .const r[22] 6,
   .add r[23] r[231] r[22], .mul r[232] r[20] r[23]]

def productWrites : Finset ℕ := {20,22,23,232,234}
def countText : Text := .seq powers (block productOps)
def countWrites := powerWrites ∪ productWrites

theorem count_eq (H d : ℕ) :
    Moves.repetitions H d 4 =
      9437184 * (H+17) * (bins H * bins H) * factor d * (H+6) := rfl

theorem multiplier_size (H : ℕ) : (9437184 * (H+17)).size ≤ 24+(H+17) :=
  ScalarBounds.size_mul (by decide +kernel) (Setup.size_self _)

theorem block_size (H d : ℕ) :
    (9437184 * (H+17) * (bins H * bins H) * factor d).size ≤ 3*H+132*d+45 := by
  have a := ScalarBounds.size_mul (bins_size H) (bins_size H)
  have b := ScalarBounds.size_mul (multiplier_size H) a
  exact (ScalarBounds.size_mul b (factor_size d).le).trans (by omega)

/-- Even the final binary countdown takes polynomially many bits. -/
theorem count_size (H d : ℕ) : (Moves.repetitions H d 4).size ≤ 4*H+132*d+51 := by
  rw [count_eq]
  exact (ScalarBounds.size_mul (block_size H d) (Setup.size_self _)).trans (by omega)

theorem product_run (room : 256 < W.hi) (fit : 4*H+132*d+51 ≤ (W.env 0).width)
    (height : s 231 = (H : ℤ)) (h : Powers H d s) :
    Runs W (block productOps) s 11 productWrites
      (fun v => v 234 = (factor d : ℤ) ∧ v 232 = (Moves.repetitions H d 4 : ℤ)) := by
  have a := Setup.size_self H
  have b := bins_size H
  have c := factor_size d
  have e := ScalarBounds.size_mul b b
  have f := multiplier_size H
  have g := ScalarBounds.size_mul f e
  have i := block_size H d
  have lift (x : ℕ) (hx : x.size ≤ (W.env 0).width) : bits (x : ℤ) ≤ (W.env 0).width := hx
  have le := lift (bins H * bins H) (e.trans (by omega))
  have lf := lift (9437184 * (H+17)) (f.trans (by omega))
  have lg := lift (9437184 * (H+17) * (bins H * bins H)) (g.trans (by omega))
  have li := lift (9437184 * (H+17) * (bins H * bins H) * factor d) (i.trans (by omega))
  have lj := GridRAM.nat_fit (by omega : H+17 ≤ (W.env 0).width)
  have lk := GridRAM.nat_fit (by omega : H+6 ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at le lf lg li lj lk
  refine Runs.block productOps ?_ ?_ ?_
  · simp [productOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, height, h.one, h.bin, h.multiplier,
      le, lf, lg, li, lj, lk, addressBits, FasterSVP.RAM.bitsN,
      show bits (1:ℤ) = 1 from rfl, show bits (17:ℤ) = 5 by decide +kernel,
      show bits (6:ℤ) = 3 by decide +kernel, show bits (9437184:ℤ) = 24 by decide +kernel]
    omega
  · simp [productOps, writesIn, Named.Op.lower, writeAddress, productWrites]
  · simp [productOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      height, h.one, h.bin, h.multiplier, count_eq]

structure Counts (H d : ℕ) (s : Memory) : Prop where
  digits : s 236 = (Moves.bits H : ℤ)
  bin : s 233 = (bins H : ℤ)
  depth : s 235 = (d : ℤ)
  multiplier : s 234 = (factor d : ℤ)
  remaining : s 232 = (Moves.repetitions H d 4 : ℤ)

theorem count_run (c : Schedule) (room : 256 < W.hi)
    (fit : 4*H+132*n+c.q.size+51 ≤ (W.env 0).width)
    (col : s 213 = (n : ℤ)) (divisor : s 214 = (c.q : ℤ)) (val : s 231 = (H : ℤ)) :
    Runs W countText s (13*H+792*n+38) countWrites (Counts H (hot c n)) := by
  have a := hot_le c n
  have small : H+132*n+c.q.size+10 ≤ (W.env 0).width := by omega
  have wide : 4*H+132*hot c n+51 ≤ (W.env 0).width := by omega
  refine (powers_run c room small col divisor val).seq (F := productWrites) (j := 11) ?_
  intro v f h
  apply (product_run room wide ((f 231 (by decide)).trans val) h).result
  rintro _ fr ⟨mult, k⟩
  exact ⟨(fr 236 (by decide)).trans h.digits, (fr 233 (by decide)).trans h.bin,
    (fr 235 (by decide)).trans h.depth, mult, k⟩

#print axioms countText
#print axioms count_size
#print axioms count_run

end CVPRelease.MoveCount
