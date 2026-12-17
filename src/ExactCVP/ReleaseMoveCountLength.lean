import ExactCVP.ReleaseMoveCountScan

/-! # Dimension counters and reconstruction of the canonical encoding length -/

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

def rowOps : Ops := [.const r[36] 1, .mul r[20] r[210] r[36]]
def colOps : Ops := [.mul r[238] r[21] r[36], .mul r[20] r[213] r[36]]
def lengthOps : Ops :=
  [.add r[238] r[238] r[21], .add r[238] r[238] r[35],
   .const r[22] 2, .mul r[20] r[210] r[213], .mul r[20] r[22] r[20],
   .add r[20] r[22] r[20], .add r[20] r[238] r[20], .mul r[237] r[22] r[20]]

def dimensionText : Text :=
  .seq (.seq (block rowOps) Setup.sizeText) (.seq (block colOps) Setup.sizeText)
def lengthText : Text := .seq dimensionText (block lengthOps)
def dimensionWrites : Finset ℕ := {20,21,22,36,238,256}
def lengthWrites : Finset ℕ := insert 237 dimensionWrites
def lengthTicks (m n : ℕ) := 7*m + 7*n + 20

theorem row_run (room : 256 < W.hi) (fit : m+2 ≤ (W.env 0).width)
    (row : s 210 = (m : ℤ)) :
    Runs W (.seq (block rowOps) Setup.sizeText) s (7*m+6) dimensionWrites
      (fun v => v 21 = (m.size : ℤ) ∧ v 36 = 1) := by
  have a := Setup.size_self m
  have start : Runs W (block rowOps) s 2 {20,36}
      (fun v => v 20 = (m : ℤ) ∧ v 36 = 1) := by
    refine Runs.block rowOps ?_ ?_ ?_
    · simp [rowOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, row, addressBits, FasterSVP.RAM.bitsN,
        show bits (1:ℤ) = 1 from rfl]
      omega
    · simp [rowOps, writesIn, Named.Op.lower, writeAddress]
    · simp [rowOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, row]
  have path := start.seq fun _ _ h =>
    (Setup.size_run room (by omega) (by omega : m.size ≤ (W.env 0).width) h.1).result
      fun _ f size => And.intro size ((f 36 (by decide)).trans h.2)
  exact path.mono (by decide) (by omega) (fun _ _ h => h)

theorem col_run (room : 256 < W.hi) (fit : m+n+2 ≤ (W.env 0).width)
    (size : s 21 = (m.size : ℤ)) (one : s 36 = 1) (col : s 213 = (n : ℤ)) :
    Runs W (.seq (block colOps) Setup.sizeText) s (7*n+6) dimensionWrites
      (fun v => v 238 = (m.size : ℤ) ∧ v 21 = (n.size : ℤ)) := by
  have a := Setup.size_self m
  have b := Setup.size_self m.size
  have c := Setup.size_self n
  have start : Runs W (block colOps) s 2 {20,238}
      (fun v => v 20 = (n : ℤ) ∧ v 238 = (m.size : ℤ)) := by
    refine Runs.block colOps ?_ ?_ ?_
    · simp [colOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, size, one, col, addressBits, FasterSVP.RAM.bitsN,
        show bits (1:ℤ) = 1 from rfl]
      omega
    · simp [colOps, writesIn, Named.Op.lower, writeAddress]
    · simp [colOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, size, one, col]
  have path := start.seq fun _ _ h =>
    (Setup.size_run room (by omega) (by omega : n.size ≤ (W.env 0).width) h.1).result
      fun _ f len => And.intro ((f 238 (by decide)).trans h.2) len
  exact path.mono (by decide) (by omega) (fun _ _ h => h)

structure Lengths (A : Basis m n) (s : Memory) : Prop where
  total : s 238 = (magnitude (Spec.basisFields A) : ℤ)
  encoded : s 237 = ((Spec.svpBits A).length : ℤ)

theorem length_block (A : Basis m n) (room : 256 < W.hi)
    (fit : m+n+(Spec.svpBits A).length+2 ≤ (W.env 0).width)
    (row : s 210 = (m : ℤ)) (col : s 213 = (n : ℤ))
    (ma : s 238 = (m.size : ℤ)) (na : s 21 = (n.size : ℤ))
    (acc : s 35 = (magnitude (fields A) : ℤ)) :
    Runs W (block lengthOps) s 8 lengthWrites (Lengths A) := by
  rw [input_length, total_eq] at fit
  have a := Setup.size_self m
  have b := Setup.size_self n
  have c := Setup.size_self m.size
  have d := Setup.size_self n.size
  have e := Setup.size_self (magnitude (fields A))
  have f := nat_fit (by omega : m.size+n.size ≤ (W.env 0).width)
  have g := nat_fit (by omega : m.size+n.size+magnitude (fields A) ≤ (W.env 0).width)
  have h := nat_fit (by omega : m*n ≤ (W.env 0).width)
  have i := nat_fit (by omega : 2*(m*n) ≤ (W.env 0).width)
  have j := nat_fit (by omega : 2+2*(m*n) ≤ (W.env 0).width)
  have k := nat_fit (by omega :
    m.size+n.size+magnitude (fields A)+(2+2*(m*n)) ≤ (W.env 0).width)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at f g h i j k
  refine Runs.block lengthOps ?_ ?_ ?_
  · simp [lengthOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ma, na, acc, row, col, f, g, h, i, j, k,
      addressBits, FasterSVP.RAM.bitsN, show bits (2:ℤ) = 2 from rfl]
    omega
  · simp [lengthOps, writesIn, Named.Op.lower, writeAddress, lengthWrites, dimensionWrites]
  · constructor <;> simp [lengthOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      ma, na, acc, row, col, input_length, total_eq]

/-- Dimensions use the same zero-aware halving loop as the entry payloads.
The field count includes both dimension tags even for an empty matrix. -/
theorem length_run (A : Basis m n) (room : 256 < W.hi)
    (fit : m+n+(Spec.svpBits A).length+2 ≤ (W.env 0).width)
    (row : s 210 = (m : ℤ)) (col : s 213 = (n : ℤ))
    (acc : s 35 = (magnitude (fields A) : ℤ)) :
    Runs W lengthText s (lengthTicks m n) lengthWrites (Lengths A) := by
  have dim := (row_run room (by omega : m+2 ≤ (W.env 0).width) row).seq_same fun _ f h =>
    col_run room (by omega : m+n+2 ≤ (W.env 0).width) h.1 h.2 ((f 213 (by decide)).trans col)
  have path := dim.seq fun _ fr h => length_block A room fit
    ((fr 210 (by decide)).trans row) ((fr 213 (by decide)).trans col)
    h.1 h.2 ((fr 35 (by decide)).trans acc)
  exact path.mono (by decide) (by unfold lengthTicks; omega) (fun _ _ h => h)

#print axioms lengthText
#print axioms length_run

end CVPRelease.MoveCount
