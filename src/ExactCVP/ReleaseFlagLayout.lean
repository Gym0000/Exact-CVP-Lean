import ExactCVP.ReleaseColumnRAM
import ExactCVP.ReleaseShortestRAMWriter
import ExactCVP.ReleaseGreedyReplay

/-! # Shared physical handoff for the projected SVP loop -/
namespace CVPRelease.FlagLayout
open Spec (Basis cvpBits)
open LinftySVP.Algorithm (Memory State)
open CVP.Parameters (Schedule)

structure Bases where
  cols : ℕ
  change : ℕ
  free : ℕ

def initial (L m n : ℕ) : Bases :=
  ⟨SafeStart.free L m n + (m*n+m),ColumnRAM.frontier L m n,
    ColumnRAM.frontier L m n + n*n⟩

structure Layout (L m n : ℕ) (a : Bases) : Prop where
  colsHigh : 258 ≤ a.cols
  changeHigh : 258 ≤ a.change
  consumed : SafeStart.free L m n + (m*n+m) ≤ a.cols
  matrix : a.cols + (n*m + m) ≤ a.change
  transformation : a.change + n*n ≤ a.free

/-- Only 244–248 are changed by a successful iteration. -/
structure Header (c : Schedule) (L m n : ℕ) (D : ℤ) (a : Bases) (i : ℕ) (u : Memory) : Prop where
  rank : u 240 = (n:ℤ)
  rows : u 241 = (m:ℤ)
  length : u 242 = (L:ℤ)
  den : u 243 = D
  cols : u 244 = (a.cols:ℤ)
  change : u 245 = (a.change:ℤ)
  next : u 246 = (a.free:ℤ)
  index : u 247 = (i:ℤ)
  left : u 248 = ((n-i:ℕ):ℤ)
  main : u 249 = ((Regime.main c n).toNat:ℤ)
  source : u 250 = (SafeStart.a L:ℤ)
  divisor : u 251 = (c.q:ℤ)
  saving : u 252 = (c.h:ℤ)
  width : u 253 = (SafeStart.initialWidth c n:ℤ)
  one : u 254 = 1
  zero : u 255 = 0

/-- The raw bit fields and the original row-major score input survive.
A prepared state may move its current column-major array and change of
basis when it needs a fresh workspace. -/
structure Data (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (a : Bases)
    (X : GramCore.Data m n) (U : Tiny.Change n) (i : ℕ) (u : Memory) : Prop where
  layout : Layout (cvpBits A t).length m n a
  header : Header c (cvpBits A t).length m n (Twice.inputDen A t) a i u
  original : RSA.RAM.Lib.WordsAt u (SafeStart.a (cvpBits A t).length) (Input.fields A t)
  scores : Edge.TableAt u (SafeStart.free (cvpBits A t).length m n) (Twice.prepare A t t 0).matrix
  target : Edge.RowAt u (SafeStart.free (cvpBits A t).length m n+m*n) (GramScale.rhs A t)
  columns : Edge.TableAt u a.cols X
  rhs : Edge.RowAt u (a.cols+n*m) (GramScale.rhs A t)
  coeff : Edge.TableAt u a.change U
  clean : Guest.Clean a.free u

def Initial (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop :=
  Data c A t (initial (cvpBits A t).length m n) (GramScale.columns A t) (1 : Tiny.Change n) 0 u

#print axioms initial
end CVPRelease.FlagLayout
