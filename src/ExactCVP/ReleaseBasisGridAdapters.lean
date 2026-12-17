import ExactCVP.ReleaseBasisGridFields

/-! # The two paid adapters surrounding the resident grid call -/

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

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

theorem frontier_mono (a : Bases) (m n : ℕ) (h : g ≤ w) :
    frontier a m n g ≤ frontier a m n w :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (GridRAM.count_mono h)) _

theorem resident_fits (a : Bases) (m n : ℕ) (hg : g ≤ w) :
    let B := GridRAM.residentWindow m n g (fieldBase a m n)
    B.hi ≤ (window a m n w).hi ∧ B.width ≤ (window a m n w).width := by
  intro B
  have top : B.hi = frontier a m n g :=
    max_eq_right (Nat.le_add_right (gridBase a m n) _)
  rw [top]
  exact ⟨frontier_mono _ _ _ hg, (GridRAM.word_mono hg).trans (Nat.le_add_left ..)⟩

/-- The only argument of the resident grid call is copied from the actual
query destination register. -/
theorem handoff_exact (lay : Layout L m n a) (f : Fields c L a X y D A w s u) :
    ∃ v, ExactRun (window a m n w) (block handoffOps) u v 1 {209} ∧
      v 209 = (fieldBase a m n : ℤ) ∧ WordsAt v (fieldBase a m n) (Spec.basisFields A) := by
  have high := field_high lay
  have cap : fieldBase a m n + QueryRAM.count m n ≤ (window a m n w).hi := prepare_room ..
  have wp : addressBits (fieldBase a m n) ≤ ((window a m n w).env 0).width :=
    address_word (i := fieldBase a m n) (by omega)
  have safe : safeBlock (window a m n w) handoffOps u := by
    simp [handoffOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses,
      f.input.args.dest, f.header.zero, wp]
    omega
  have wr : writesIn {209} handoffOps u := by simp [handoffOps, writesIn, lower, writeAddress]
  have path := ExactRun.ofBlock handoffOps safe wr
  refine ⟨_, path, ?_, wordsAt_frame f.canonical.fields path.frame ?_⟩
  · simp [handoffOps, evalBlock, lower, eval, Finsupp.update_apply, f.input.args.dest, f.header.zero]
  · apply Finset.disjoint_left.mpr
    intro i hi hit
    rw [Finset.mem_singleton] at hi
    rw [mem_rg] at hit
    omega

/-- These words are all copied from the resident grid return. The descriptor
is useful after low arithmetic registers have been reused. -/
structure Profile (a : Bases) (m n g : ℕ) (s : Memory) : Prop where
  base : s 236 = (gridBase a m n : ℤ)
  count : s 237 = (GridRAM.count m n g : ℤ)
  measured : s 238 = (g : ℤ)
  next : s 239 = (frontier a m n g : ℤ)

theorem publish_exact (lay : Layout L m n a) (hg : Grid.entryBits A ≤ w) (zero : s 255 = 0)
    (result : GridRAM.Result A (fieldBase a m n + 2) (gridBase a m n) s) :
    ∃ u, ExactRun (window a m n w) (block publishOps) s u 4 outRegs ∧
      Profile a m n (Grid.entryBits A) u := by
  let W := window a m n w
  let g := Grid.entryBits A
  have high := grid_high lay
  have bound : gridBase a m n + 2*GridRAM.count m n g ≤ W.hi := frontier_mono a m n hg
  have base : addressBits (gridBase a m n) ≤ (W.env 0).width :=
    address_word (i := gridBase a m n) (by omega)
  have len : addressBits (GridRAM.count m n g) ≤ (W.env 0).width :=
    address_word (i := GridRAM.count m n g) (by omega)
  have endp : addressBits (frontier a m n g) ≤ (W.env 0).width := address_word bound
  have sz : addressBits g ≤ (W.env 0).width := by
    have data : GridRAM.wordBound m n g ≤ W.width := (resident_fits a m n hg).2
    unfold GridRAM.wordBound at data
    exact (Setup.size_self g).trans ((show g ≤ W.width by omega).trans (ColumnRAM.env_width W))
  have cursor : s 34 = (frontier a m n g : ℤ) := by
    rw [result.cursor, GridRAM.output_length]
    rfl
  dsimp only [g] at len sz endp cursor
  have safe : safeBlock W publishOps s := by
    simp [publishOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, zero, result.args.dest, result.header.length, result.header.size,
      cursor, base, len, endp, sz]
    omega
  have wr : writesIn outRegs publishOps s := by
    simp [publishOps, writesIn, lower, writeAddress, outRegs]
  refine ⟨_, ExactRun.ofBlock publishOps safe wr, ?_⟩
  constructor <;> simp [publishOps, evalBlock, lower, eval, Finsupp.update_apply, zero,
    result.args.dest, result.header.length, result.header.size, cursor]

theorem publish_keep (fr : SameOutside outRegs s u) (i : ℕ) (h : i < 236 ∨ 239 < i) :
    u i = s i := by
  apply fr
  simp only [outRegs, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem publish_words {p : ℕ} {xs : List ℤ} (fr : SameOutside outRegs s u) (hi : 257 < p)
    (data : WordsAt s p xs) : WordsAt u p xs :=
  fun i => (publish_keep fr _ (by omega)).trans (data i)

theorem published_grid (lay : Layout L m n a) (fr : SameOutside outRegs s u)
    (h : GridRAM.Result A (fieldBase a m n + 2) (gridBase a m n) s) :
    GridRAM.Result A (fieldBase a m n + 2) (gridBase a m n) u := by
  have hi := field_high lay
  refine ⟨?_, publish_words fr (by omega) h.input, ?_, publish_words fr (grid_high lay) h.table,
    (publish_keep fr _ (by decide)).trans h.remaining, (publish_keep fr _ (by decide)).trans h.cursor⟩
  · constructor <;> rw [publish_keep fr _ (by decide)]
    all_goals first | exact h.args.rows | exact h.args.cols | exact h.args.src | exact h.args.dest
  · constructor <;> rw [publish_keep fr _ (by decide)]
    all_goals first
      | exact h.header.size | exact h.header.denom | exact h.header.exp | exact h.header.height
      | exact h.header.length | exact h.header.transitions | exact h.header.one
      | exact h.header.seed | exact h.header.mulNum | exact h.header.mulDen

#print axioms frontier_mono
#print axioms resident_fits
#print axioms handoff_exact
#print axioms publish_exact
#print axioms publish_keep
#print axioms publish_words
#print axioms published_grid

end CVPRelease.BasisGrid
