import ExactCVP.ReleaseGridRAMArithmetic

/-! # Complete first stage, including the paid dyadic seed -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {m n g p d : ℕ}

def shapeText : Text := .seq (block denomOps) (block heightOps)
def factorText : Text := .seq maxText (block squareOps)
def paramsText : Text := .seq shapeText (.seq factorText Setup.powText)
def prepare : Text := .seq scanText paramsText

def shapeWrites := denWrites ∪ heightWrites
def factorWrites := maxWrites ∪ ({31,32} : Finset ℕ)
def paramWrites := shapeWrites ∪ (factorWrites ∪ Setup.loopWrites)
def prepWrites := scanWrites ∪ paramWrites

def paramTicks (m n g : ℕ) := 17 + (12 + (1 + (exponent m n g * 6 + 3)))
def prepTicks (m n g : ℕ) := scanTicks m n g + paramTicks m n g

theorem mem_prep {a : ℕ} : a ∈ prepWrites ↔
    (20 ≤ a ∧ a ≤ 34) ∨ a = 37 ∨ a = 256 := by
  simp only [prepWrites, paramWrites, shapeWrites, factorWrites, denWrites, heightWrites,
    maxWrites, Setup.loopWrites, Finset.mem_union, mem_scan, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Permanently parked parameters. Register 37 represents the seed numerator. -/
structure Header (m n g : ℕ) (s : Memory) : Prop where
  size : s 25 = (g : ℤ)
  denom : s 26 = (Grid.denomBits m n g : ℤ)
  exp : s 27 = (exponent m n g : ℤ)
  height : s 28 = (Grid.matrixHeight m n g : ℤ)
  length : s 29 = (count m n g : ℤ)
  transitions : s 30 = (last m n g : ℤ)
  one : s 37 = 1
  seed : s 21 = ((2 ^ exponent m n g : ℕ) : ℤ)
  mulNum : s 31 = ((ratio n).1 : ℤ)
  mulDen : s 32 = ((ratio n).2 : ℤ)

theorem Header.seed_pair (h : Header m n g s) :
    s 37 = ((Grid.seed n (Grid.denomBits m n g)).1 : ℤ) ∧
    s 21 = ((Grid.seed n (Grid.denomBits m n g)).2 : ℤ) := ⟨h.one, h.seed⟩

theorem shape_run (room : 256 < W.hi) (fit : wordBound m n g ≤ (W.env 0).width)
    (rows : s 210 = (m : ℤ)) (cols : s 213 = (n : ℤ)) (size : s 24 = (g : ℤ)) :
    Runs W shapeText s 17 shapeWrites (fun u => Exponents m n g u ∧ Dimensions m n g u) := by
  apply (denom_run room fit rows cols size).seq (j := 9) (F := heightWrites)
  intro v fr h
  apply (height_run room fit ((fr 210 (by decide)).trans rows)
    ((fr 213 (by decide)).trans cols) h).result
  intro u f dim
  exact ⟨⟨(f 37 (by decide)).trans h.one, (f 22 (by decide)).trans h.two,
    (f 25 (by decide)).trans h.size, (f 26 (by decide)).trans h.denom,
    (f 27 (by decide)).trans h.exp⟩, dim⟩

/-- The same physical maximum used for sizes gives the special denominator
one when n vanishes, and 2n otherwise. -/
theorem factor_run (room : 256 < W.hi) (fit : 2*n+2 ≤ (W.env 0).width)
    (one : s 37 = 1) (dim : Dimensions m n g s) :
    Runs W factorText s 12 factorWrites
      (fun u => u 31 = ((ratio n).1 : ℤ) ∧ u 32 = ((ratio n).2 : ℤ)) := by
  have test := max_run (a := 1) (b := 2*n) (g := 2*n+1) room fit
    (by rw [Nat.size_one]; omega) ((Setup.size_self _).trans (by omega)) dim.unit dim.twice
  exact test.seq fun _ fr v => square_run room (by omega : 2*n+1 ≤ (W.env 0).width)
    ((fr 37 (by decide)).trans one) ((fr 21 (by decide)).trans dim.twice) v

theorem params_run (room : 256 < W.hi) (fit : wordBound m n g ≤ (W.env 0).width)
    (rows : s 210 = (m : ℤ)) (cols : s 213 = (n : ℤ)) (size : s 24 = (g : ℤ)) :
    Runs W paramsText s (paramTicks m n g) paramWrites (Header m n g) := by
  have small : 2*n+2 ≤ (W.env 0).width := by unfold wordBound at fit; omega
  have power : exponent m n g + 1 ≤ (W.env 0).width := by
    have : exponent m n g ≤ Grid.matrixHeight m n g := Nat.le_add_right _ _
    unfold wordBound at fit
    omega
  refine (shape_run room fit rows cols size).seq (F := factorWrites ∪ Setup.loopWrites)
    (j := 12 + (1 + (exponent m n g * 6 + 3))) ?_
  rintro v _ ⟨h, dim⟩
  refine (factor_run room small h.one dim).seq (F := Setup.loopWrites)
    (j := 1 + (exponent m n g * 6 + 3)) ?_
  rintro w fw ⟨a,b⟩
  apply (Setup.pow_run room (by omega) power ((fw 20 (by decide)).trans dim.power)).result
  intro z fz seed
  have fr := frame_union_trans fw fz
  exact ⟨(fr 25 (by decide)).trans h.size, (fr 26 (by decide)).trans h.denom,
    (fr 27 (by decide)).trans h.exp, (fr 28 (by decide)).trans dim.height,
    (fr 29 (by decide)).trans dim.length, (fr 30 (by decide)).trans dim.transitions,
    (fr 37 (by decide)).trans h.one, seed, (fz 31 (by decide)).trans a, (fz 32 (by decide)).trans b⟩

/-- Stage one places no condition on the output buffer, scratch or control cell. -/
theorem prepare_run (A : Basis m n) (high : 257 < p) (top : p+2*(m*n) ≤ W.hi)
    (fit : wordBound m n (Grid.entryBits A) ≤ W.width)
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    Runs W prepare s (prepTicks m n (Grid.entryBits A)) prepWrites
      (Header m n (Grid.entryBits A)) := by
  have wide : wordBound m n (Grid.entryBits A) ≤ (W.env 0).width :=
    fit.trans (by simp [Window.env]; omega)
  have small : m+n+Grid.entryBits A+2 ≤ (W.env 0).width := by unfold wordBound at wide; omega
  exact (scan_run A high top small args data).seq fun _ fr v =>
    params_run (by omega) wide ((fr 210 (by decide)).trans args.rows)
      ((fr 213 (by decide)).trans args.cols) v

#print axioms prepare
#print axioms prepare_run

end CVPRelease.GridRAM
