import ExactCVP.ReleaseBasisGridGrid

/-! # Reading the resident arrays from the physical return -/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

/-- Decode the row-major canonical fields using the returned base and stride.
The type indices only restrict which cells the mathematical reader observes. -/
def readBasis (s : Memory) (m n : ℕ) : Basis m n :=
  fun i j => GridRAM.pairValue s ((s 234).toNat + 2) (i.val * (s 231).toNat + j.val)

/-- Both the base and the number of pairs come from executed instructions. -/
def readGrid (s : Memory) : List ℚ :=
  (List.range (s 237).toNat).map (GridRAM.pairValue s (s 236).toNat)

theorem read_rows (h : QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n)
    D (rows X) 1 s) : ProjectRows.readRows s m n = GramRebase.matrix X := by
  funext i j
  rw [ProjectRows.readRows, h.args.left, h.args.cols, Int.toNat_natCast, Int.toNat_natCast]
  exact h.left i j

theorem read_basis {p : ℕ} (base : s 234 = (p : ℤ)) (stride : s 231 = (n : ℤ))
    (fields : WordsAt s p (Spec.basisFields A)) : readBasis s m n = A := by
  funext i j
  have h := GridRAM.pair_at (GridRAM.basis_words.mp fields).2.2 i j
  rw [readBasis, base, stride, Int.toNat_natCast, Int.toNat_natCast, GridRAM.pairValue,
    h.1, h.2, Int.cast_natCast, Rat.num_div_den]

theorem Fields.readback (h : Fields c L a X y D A w s u) :
    ProjectRows.readRows u m n = GramRebase.matrix X ∧ readBasis u m n = A ∧
    Guest.Clean (u 204).toNat u :=
  ⟨read_rows h.input, read_basis h.input.args.dest h.input.args.cols h.canonical.fields,
    by rw [h.next, Int.toNat_natCast]; exact h.clean⟩

namespace Result
variable (h : Result c L a X y D A w s u)
include h

theorem decode : readGrid u = GridSolve.widths A := by
  rw [readGrid, h.profile.count, h.profile.base, Int.toNat_natCast, Int.toNat_natCast]
  exact h.grid.decode

theorem readback :
    ProjectRows.readRows u m n = GramRebase.matrix X ∧ readBasis u m n = A ∧
    readGrid u = GridSolve.widths A ∧ Guest.Clean (u 239).toNat u :=
  ⟨read_rows h.input, read_basis h.input.args.dest h.input.args.cols h.canonical.fields,
    h.decode, by rw [h.profile.next, Int.toNat_natCast]; exact h.clean⟩

/-- The logical width list can be recovered using only memory and the shape.
This also verifies the ordering used by the finite solver's position filter. -/
theorem current :
    readGrid u = GridSolve.widths (readBasis u m n) ∧
    ∀ d, (readGrid u).filter (GridSolve.allowed (readBasis u m n) d) = GridSolve.positions A d := by
  rw [h.readback.2.1, h.decode]
  exact ⟨rfl, fun _ => rfl⟩

theorem resident :
    Edge.TableAt u (u 232).toNat (GramRebase.matrix X) ∧
    Edge.TableAt u (u 233).toNat (1 : MatVec.Mat n n) ∧
    WordsAt u (u 234).toNat (Spec.basisFields A) ∧
    WordsAt u (u 236).toNat (GridRAM.pack (Grid.squares (Grid.matrixGrid A))) := by
  rw [h.input.args.left, h.input.args.right, h.input.args.dest, h.profile.base]
  simp only [Int.toNat_natCast]
  exact ⟨h.input.left, h.input.right, h.canonical.fields, h.grid.table⟩

theorem addresses :
    u 209 = u 234 ∧ u 236 = u 212 ∧ u 236 = u 204 ∧
    (u 236).toNat = (u 234).toNat + (Spec.basisFields A).length ∧
    u 237 = u 29 ∧ u 238 = u 25 ∧ u 239 = u 34 ∧
    (u 239).toNat = (u 236).toNat + 2*(u 237).toNat := by
  rw [h.pointer, h.input.args.dest, h.profile.base, h.grid.args.dest, h.endFields,
    h.profile.count, h.grid.header.length, h.profile.measured, h.grid.header.size,
    h.profile.next, h.grid.cursor, GridRAM.output_length, Wire.basisFields_length]
  simp only [Int.toNat_natCast, frontier, gridBase_eq, QueryRAM.count, and_self]

theorem pair (i : ℕ) (hi : i < (u 237).toNat) :
    let p := (u 236).toNat + 2*i
    GridRAM.PairAt u p (Grid.square (Grid.matrixWidth A i)) ∧
    0 < u p ∧ 0 < u (p+1) ∧
    bits (u p) ≤ 2*Grid.storedBits n (Grid.matrixHeight m n (u 238).toNat) ∧
    bits (u (p+1)) ≤ 2*Grid.storedBits n (Grid.matrixHeight m n (u 238).toNat) := by
  rw [h.profile.count, Int.toNat_natCast] at hi
  rw [h.profile.base, h.profile.measured, Int.toNat_natCast, Int.toNat_natCast]
  have bound : i < (GridRAM.output A).length := by rw [GridRAM.output_length]; exact hi
  have good := h.grid.positive bound
  exact ⟨h.grid.pair (Nat.le_of_lt_succ hi), good.1, good.2, h.grid.widths bound⟩

theorem change (lay : Layout L m n a) (U : Tiny.Change n) (old : Edge.TableAt s a.change U) :
    Edge.TableAt u a.change U := h.preserved.change lay U old

end Result

#print axioms read_rows
#print axioms read_basis
#print axioms Fields.readback
#print axioms Result.decode
#print axioms Result.readback
#print axioms Result.current
#print axioms Result.resident
#print axioms Result.addresses
#print axioms Result.pair
#print axioms Result.change

end CVPRelease.BasisGrid
