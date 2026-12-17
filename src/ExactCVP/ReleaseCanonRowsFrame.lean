import ExactCVP.ReleaseCanonRowsResult

/-! # Live data across preparation

Grid's temporary low descriptors are restored at return. The published
registers 230–255 and every high word below the old frontier stay unchanged
at every tick, including inside the kernel.
-/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open BasisGrid (rowBase unitBase fieldBase gridBase frontier)
variable {U : Tiny.Change n} {b : Memory} {r : ℕ}

theorem Frame.words {xs : List ℤ} (fr : Frame f m n s z)
    (lo : 257 ≤ p) (hi : p+xs.length ≤ f) (h : WordsAt s p xs) : WordsAt z p xs :=
  fun i => (fr.high _ (by omega) (by omega)).trans (h i)

theorem Frame.preserved (fr : Frame (frontier a m n g) m n s z) :
    BasisGrid.Preserved a s z := by
  have cap := BasisGrid.frontier_eq a m n g
  exact ⟨fun i lo hi => fr.registers _ (by omega) hi, fun i lo hi => fr.high _ lo (by omega)⟩

theorem Frame.payload (fr : Frame (frontier a m n g) m n s z)
    (lay : Layout (cvpBits B t).length m n a) (pay : BasisGrid.Payload B t a X U s) :
    BasisGrid.Payload B t a X U z := by
  let l := (cvpBits B t).length
  have lo : 258 ≤ SafeStart.a l := (SafeStart.beyond l).1
  have eq : SafeStart.a l + (Input.fields B t).length = SafeStart.free l m n :=
    SafeStart.free_eq B t l
  have endp : SafeStart.free l m n + (m*n+m) ≤ a.cols := lay.consumed
  have := ProjectRows.original_end lay
  have := BasisGrid.frontier_eq a m n g
  have packed := BasisGrid.packed_of_high lay (GramRAM.packed_iff.mpr ⟨pay.columns,pay.rhs⟩)
    fr.preserved.high
  refine ⟨fr.words (by exact le_trans (by decide) lo) ?_ pay.original, ?_, ?_,
    (GramRAM.packed_iff.mp packed).1, packed.target, fr.preserved.change lay U pay.change⟩
  · change SafeStart.a l + _ ≤ _
    omega
  · intro i j
    have := Edge.flat_bound i j
    change z (SafeStart.free l m n + i.val*n + j.val) = _
    exact (fr.high _ (by omega) (by omega)).trans (pay.scores i j)
  · intro i
    change z (SafeStart.free l m n + m*n + i.val) = _
    exact (fr.high _ (by omega) (by omega)).trans (pay.target i)

/-- The parts of the Grid result that are live even while DenomRAM
borrows the low header words. The new clean suffix starts at the zero row. -/
structure Resident (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (A : Basis m n) (r : ℕ) (b z : Memory) : Prop
    extends BasisGrid.Original c L a X y D b z where
  input : QueryRAM.Input (rowBase a m n) (unitBase a m n) (fieldBase a m n)
    D (BasisGrid.rows X) 1 z
  canonical : QueryRAM.Output (fieldBase a m n) r A z
  profile : BasisGrid.Profile a m n (Grid.entryBits A) z
  table : WordsAt z (gridBase a m n) (GridRAM.pack (Grid.squares (Grid.matrixGrid A)))
  clean : Guest.Clean (zeros (frontier a m n (Grid.entryBits A)) m n) z

theorem Frame.resident (fr : Frame (frontier a m n (Grid.entryBits A)) m n s z)
    (lay : Layout L m n a) (res : BasisGrid.Result c L a X y D A r b s) :
    Resident c L a X y D A r b z := by
  have := BasisGrid.row_high lay
  have := BasisGrid.rows_end a m n
  have := BasisGrid.unit_start a m n
  have := BasisGrid.unit_end a m n
  have := BasisGrid.gridBase_eq a m n
  have hi : gridBase a m n ≤ frontier a m n (Grid.entryBits A) := Nat.le_add_right ..
  refine ⟨res.toOriginal.keep lay fr.preserved, ⟨?_, ?_, ?_⟩,
    QueryRAM.Output.ofWords (fr.words (by omega) ?_ res.canonical.fields) res.canonical.fits,
    ?_, fr.words (by omega) ?_ res.grid.table, fr.clean res.clean⟩
  · constructor <;> rw [fr.registers _ (by decide) (by decide)]
    all_goals first
      | exact res.input.args.rows | exact res.input.args.cols | exact res.input.args.left
      | exact res.input.args.right | exact res.input.args.dest | exact res.input.args.denom
  · intro i j
    have := Edge.flat_bound i j
    exact (fr.high _ (by omega) (by omega)).trans (res.input.left i j)
  · intro i j
    have := Edge.flat_bound i j
    exact (fr.high _ (by omega) (by omega)).trans (res.input.right i j)
  · rw [show (Spec.basisFields A).length = QueryRAM.count m n from Wire.basisFields_length A]
    omega
  · constructor <;> rw [fr.registers _ (by decide) (by decide)]
    all_goals first
      | exact res.profile.base | exact res.profile.count
      | exact res.profile.measured | exact res.profile.next
  · change gridBase a m n + (GridRAM.pack (GridRAM.output A)).length ≤ _
    rw [GridRAM.pack_length, GridRAM.output_length]
    exact le_rfl

theorem Result.grid (out : Result (frontier a m n (Grid.entryBits A)) w A t s z)
    (lay : Layout L m n a) (res : BasisGrid.Result c L a X y D A r b s) :
    GridRAM.Result A (fieldBase a m n+2) (gridBase a m n) z := by
  have old := out.frame.resident lay res
  have high := BasisGrid.grid_high lay
  have top : 257 < frontier a m n (Grid.entryBits A) := high.trans_le (Nat.le_add_right ..)
  have keep (i : ℕ) (hi : i = 21 ∨ 24 ≤ i ∧ i ≤ 37 ∨ 210 ≤ i ∧ i ≤ 213) :
      z i = s i := by
    apply out.restored
    simp only [Finset.mem_sdiff, mem_writes, saved, Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨?_, (GridRAM.basis_words.mp old.canonical.fields).2.2, ?_, old.table,
    (keep _ (by omega)).trans res.grid.remaining, (keep _ (by omega)).trans res.grid.cursor⟩
  · constructor <;> rw [keep _ (by omega)]
    all_goals first
      | exact res.grid.args.rows | exact res.grid.args.cols
      | exact res.grid.args.src | exact res.grid.args.dest
  · constructor <;> rw [keep _ (by omega)]
    all_goals first
      | exact res.grid.header.size | exact res.grid.header.denom | exact res.grid.header.exp
      | exact res.grid.header.height | exact res.grid.header.length
      | exact res.grid.header.transitions | exact res.grid.header.one | exact res.grid.header.seed
      | exact res.grid.header.mulNum | exact res.grid.header.mulDen

theorem Resident.readback (old : Resident c L a X y D A r b z)
    (grid : GridRAM.Result A (fieldBase a m n+2) (gridBase a m n) z) :
    ProjectRows.readRows z m n = GramRebase.matrix X ∧ BasisGrid.readBasis z m n = A ∧
    BasisGrid.readGrid z = GridSolve.widths A := by
  refine ⟨BasisGrid.read_rows old.input, BasisGrid.read_basis old.input.args.dest
    old.input.args.cols old.canonical.fields, ?_⟩
  rw [BasisGrid.readGrid, old.profile.count, old.profile.base,
    Int.toNat_natCast, Int.toNat_natCast]
  exact grid.decode

#print axioms Frame.payload
#print axioms Frame.resident
#print axioms Result.grid
#print axioms Resident.readback

end CVPRelease.CanonRows
