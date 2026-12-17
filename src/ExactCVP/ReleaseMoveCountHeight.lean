import ExactCVP.ReleaseMoveCountLength

/-! # From the grid shape and the encoded length to the movement height -/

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

open GridRAM (nat_fit)
variable {W : Window} {s : Memory} {m n w : ℕ}

/-- Compute the storage exponent from grid height and transition count.
No grid pairs or dyadic seed are needed for these counters. -/
def exponentOps : Ops :=
  [.add r[20] r[21] r[37], .mul r[20] r[20] r[30],
   .add r[23] r[28] r[37], .add r[23] r[23] r[20],
   .add r[20] r[213] r[22], .add r[230] r[20] r[23]]

def heightOps : Ops :=
  [.add r[20] r[237] r[230], .add r[20] r[20] r[22], .mul r[231] r[213] r[20]]

def heightText : Text := .seq GridRAM.shapeText (.seq (block exponentOps) (block heightOps))

def heightWrites := GridRAM.shapeWrites ∪ ({20,23,230,231} : Finset ℕ)

theorem exponent_run (A : Basis m n) (room : 256 < W.hi)
    (fit : GridRAM.wordBound m n (entryBits A) ≤ (W.env 0).width)
    (col : s 213 = (n : ℤ)) (h : GridRAM.Exponents m n (entryBits A) s)
    (dim : GridRAM.Dimensions m n (entryBits A) s) :
    Runs W (block exponentOps) s 6 {20,23,230}
      (fun v => v 230 = (Moves.gridExponent A : ℤ)) := by
  let M := Grid.matrixHeight m n (entryBits A)
  let N := GridRAM.last m n (entryBits A)
  change m+6*n+entryBits A+2*(m*n)+n*entryBits A+M+(N+1)+
    2*(M+1+(2*n+1)*N)+10 ≤ _ at fit
  have a := Setup.size_self n
  have b := Setup.size_self M
  have c := Setup.size_self N
  have d := nat_fit (by omega : 2*n ≤ (W.env 0).width)
  have e := nat_fit (by omega : 2*n+1 ≤ (W.env 0).width)
  have f := nat_fit (by omega : (2*n+1)*N ≤ (W.env 0).width)
  have g := nat_fit (by omega : M+1 ≤ (W.env 0).width)
  have i := nat_fit (by omega : M+1+(2*n+1)*N ≤ (W.env 0).width)
  have j := nat_fit (by omega : n+2 ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at d e f g i j
  dsimp only [M, N] at b c f g i fit
  refine Runs.block exponentOps ?_ ?_ ?_
  · simp [exponentOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, col, dim.twice, dim.transitions, dim.height,
      h.one, h.two, d, e, f, g, i, j, addressBits, FasterSVP.RAM.bitsN,
      show bits (1:ℤ) = 1 from rfl, show bits (2:ℤ) = 2 from rfl]
    omega
  · simp [exponentOps, writesIn, Named.Op.lower, writeAddress]
  · simp [exponentOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      col, dim.twice, dim.transitions, dim.height, h.one, h.two, Moves.gridExponent,
      Grid.storedBits, GridRAM.last]

theorem height_block (A : Basis m n) (room : 256 < W.hi)
    (fit : n+(Spec.svpBits A).length+Moves.gridExponent A+2 ≤ (W.env 0).width)
    (col : s 213 = (n : ℤ)) (two : s 22 = 2) (len : s 237 = ((Spec.svpBits A).length : ℤ))
    (u : s 230 = (Moves.gridExponent A : ℤ)) :
    Runs W (block heightOps) s 3 {20,231}
      (fun v => v 231 = (Moves.height A (Moves.gridExponent A) : ℤ)) := by
  have a := Setup.size_self n
  have b := Setup.size_self (Spec.svpBits A).length
  have c := Setup.size_self (Moves.gridExponent A)
  have d := nat_fit (by omega :
    (Spec.svpBits A).length + Moves.gridExponent A ≤ (W.env 0).width)
  have e := nat_fit (by omega :
    (Spec.svpBits A).length + Moves.gridExponent A + 2 ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_ofNat] at d e
  refine Runs.block heightOps ?_ ?_ ?_
  · simp [heightOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, col, two, len, u, d, e,
      addressBits, FasterSVP.RAM.bitsN, show bits (2:ℤ) = 2 from rfl]
    omega
  · simp [heightOps, writesIn, Named.Op.lower, writeAddress]
  · simp [heightOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      col, two, len, u, height_exact]

structure Heights (A : Basis m n) (s : Memory) : Prop where
  width : s 25 = (entryBits A : ℤ)
  exponent : s 230 = (Moves.gridExponent A : ℤ)
  height : s 231 = (Moves.height A (Moves.gridExponent A) : ℤ)

theorem height_run (A : Basis m n) (room : 256 < W.hi)
    (fit : 2*uBound m n w ≤ (W.env 0).width) (hw : (Spec.svpBits A).length ≤ w)
    (row : s 210 = (m : ℤ)) (col : s 213 = (n : ℤ)) (g : s 24 = (entryBits A : ℤ))
    (len : s 237 = ((Spec.svpBits A).length : ℤ)) :
    Runs W heightText s 26 heightWrites (Heights A) := by
  have wide : GridRAM.wordBound m n (entryBits A) ≤ (W.env 0).width :=
    (GridRAM.word_mono ((entry_le A).trans hw)).trans
      (by change uBound m n w ≤ _; omega)
  have small : n+(Spec.svpBits A).length+Moves.gridExponent A+2 ≤ (W.env 0).width := by
    have := budget_basic m n w
    have := u_le A hw
    omega
  refine (GridRAM.shape_run room wide row col g).seq (F := {20,23,230,231}) (j := 9) ?_
  rintro v f ⟨h, dim⟩
  have col' := (f 213 (by decide)).trans col
  have path := (exponent_run A room wide col' h dim).seq fun _ fr u =>
    (height_block A room small ((fr 213 (by decide)).trans col')
      ((fr 22 (by decide)).trans h.two) ((fr 237 (by decide)).trans
        ((f 237 (by decide)).trans len)) u).result
          fun _ ff hh => And.intro ((ff 230 (by decide)).trans u) hh
  apply path.mono (by decide) le_rfl
  rintro _ fr ⟨u, hh⟩
  exact ⟨(fr 25 (by decide)).trans h.size, u, hh⟩

#print axioms heightText
#print axioms height_run

end CVPRelease.MoveCount
