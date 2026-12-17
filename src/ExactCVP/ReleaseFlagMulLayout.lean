import ExactCVP.ReleasePivotUse
import ExactCVP.ReleaseGramRebase

/-!
# Packed right multiplication

The high inputs may alias each other. The first pass uses only the packed
array, the right factor and five of the six public header words. Its output
ends exactly where the second pass will start.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

/-- Address of the accumulated change matrix, just past the copied target. -/
def square (d m n : ℕ) := d + (n+1)*m

/-- First unused cell after both outputs. -/
def frontier (d m n : ℕ) := square d m n + n*n

theorem square_eq (d m n : ℕ) : square d m n = d + n*m + m := by
  rw [square, Nat.succ_mul, Nat.add_assoc]

/-- Only the first pass needs this much room. -/
structure BasisLayout (W : Window) (x b d m n : ℕ) : Prop where
  xHigh : 257 < x
  vHigh : 257 < b
  xEnd : square x m n ≤ d
  vEnd : b+n*n ≤ d
  room : square d m n ≤ W.hi

/-- Input words used by the basis product and target copy. -/
structure BasisInput (x b d : ℕ) (X : Data m n) (y : Column m) (V : Tiny.Change n)
    (s : Mem) : Prop where
  rows : s 210 = m
  cols : s 211 = n
  base : s 212 = x
  right : s 214 = b
  dst : s 215 = d
  packed : GramRAM.Packed s x X y
  factor : Stored s b V

/-- Scratch bank, pass descriptors, first return pointer, and packed output. -/
noncomputable def basisWrites (d m n : ℕ) : Finset ℕ :=
  insert ctl (Finset.Icc 75 99 ∪ Finset.Icc 200 202 ∪ {216} ∪ Finset.Ico d (square d m n))

theorem mem_basisWrites {i d m n : ℕ} :
    i ∈ basisWrites d m n ↔ i = 256 ∨ 75 ≤ i ∧ i ≤ 99 ∨ 200 ≤ i ∧ i ≤ 202 ∨
      i = 216 ∨ d ≤ i ∧ i < square d m n := by
  simp only [basisWrites, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
    Finset.mem_singleton, Finset.mem_Ico, show ctl = 256 from rfl, or_assoc]

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

namespace BasisLayout

variable (lay : BasisLayout W x b d m n)
include lay

theorem high : 257 < d := by
  have := lay.vHigh
  have := lay.vEnd
  omega

theorem space : Space W d n m := by
  have := lay.room
  rw [square_eq] at this
  have := Nat.le_mul_self n
  have := lay.vEnd
  exact ⟨lay.high, by omega, by omega, by omega⟩

theorem target : Space W (d+n*m) 1 m := by
  have := lay.high
  have room := lay.room
  rw [square_eq] at room
  exact ⟨by omega, by simpa only [one_mul] using room, by omega, by omega⟩

theorem rightSpace : Space W b n n := by
  have := lay.vEnd
  have := lay.space.stop
  exact ⟨lay.vHigh, by omega, lay.space.rows, lay.space.rows⟩

theorem inputRoom : x + (n+1)*m ≤ W.hi :=
  lay.xEnd.trans ((Nat.le_add_right _ _).trans lay.room)

theorem columnRoom : x + n*m ≤ W.hi := by
  have h := lay.inputRoom
  rw [Nat.succ_mul] at h
  omega

end BasisLayout

theorem columns_sub (d m n : ℕ) : area d n m ⊆ basisWrites d m n := by
  intro i hi
  simp [area, show ctl = 256 from rfl] at hi
  rw [mem_basisWrites, square_eq]
  omega

theorem target_sub (d m n : ℕ) : area (d+n*m) 1 m ⊆ basisWrites d m n := by
  intro i hi
  simp [area, show ctl = 256 from rfl] at hi
  rw [mem_basisWrites, square_eq]
  omega

theorem BasisInput.keep (h : BasisInput x b d X y V s) (lay : BasisLayout W x b d m n)
    (fr : SameOutside (basisWrites d m n) s u) : BasisInput x b d X y V u := by
  have high := lay.high
  have saved (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 215) :=
    fr i (by rw [mem_basisWrites]; omega)
  refine ⟨(saved 210 le_rfl (by decide)).trans h.rows,
    (saved 211 (by decide) (by decide)).trans h.cols,
    (saved 212 (by decide) (by decide)).trans h.base,
    (saved 214 (by decide) (by decide)).trans h.right,
    (saved 215 (by decide) le_rfl).trans h.dst, ?_, ?_⟩
  · intro j hj r
    have := lay.xHigh
    have cap := lay.xEnd
    rw [square_eq] at cap
    have := Nat.mul_le_mul_right m hj
    exact (fr _ (by rw [mem_basisWrites]; omega)).trans (h.packed j hj r)
  · intro i j
    have := lay.vHigh
    have := lay.vEnd
    have := Edge.flat_bound i j
    exact (fr _ (by rw [mem_basisWrites]; unfold addr; omega)).trans (h.factor i j)

/-- A mathematical row view of the packed columns. No rearrangement is executed. -/
def rowsOf (X : Data m n) : Matrix (Fin m) (Fin n) ℤ := fun r k => X k r

theorem cell_eq (X : Data m n) (V : Tiny.Change n) (j : Fin n) (r : Fin m) :
    GramRebase.multiply X V j r = (rowsOf X * V) r j := by
  rw [GramRebase.multiply, GramCore.dot_eq, Matrix.mul_apply]
  rfl

theorem rows_fit (hx : FitsTable wx X) : FitsTable wx (rowsOf X) :=
  fun r k => hx k r

theorem packed_width (hx : GramRAM.Small wx X y) (hv : FitsTable wv V) :
    GramRAM.Small (productWidth n wx wv) (GramRebase.multiply X V) y := by
  constructor
  · intro j r
    rw [cell_eq]
    exact Dot.result_width (rows_fit hx.1) hv r j
  · intro r
    exact (hx.2 r).trans (by unfold productWidth; omega)

#print axioms BasisInput.keep
#print axioms cell_eq
#print axioms packed_width

end CVPRelease.FlagMul

