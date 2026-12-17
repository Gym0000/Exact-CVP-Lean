import ExactCVP.ReleaseBasisGridIndex

/-! # The signed rectangular transpose at the zero cut -/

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

/-- Assertions shared by all returns, irrespective of the frontier. -/
structure Original (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (s u : Memory) : Prop where
  preserved : Preserved a s u
  header : Header c L m n D a n u
  packed : GramRAM.Packed u a.cols X y

theorem Original.keep (h : Original c L a X y D s u) (lay : Layout L m n a)
    (fr : Preserved a u v) : Original c L a X y D s v :=
  ⟨h.preserved.trans fr, fr.header h.header, packed_of_high lay h.packed fr.high⟩

theorem zero_rows (X : Data m n) (y : Column m) :
    GramRebase.projected X y 0 = GramRebase.matrix X := by
  funext i j
  have hj : Pick.offset 0 j = j := Fin.ext (Nat.zero_add _)
  change X (Pick.offset 0 j) i = X j i
  rw [hj]

theorem zero_scale (X : Data m n) (y : Column m) (D : ℤ) : GramRebase.scale X y D 0 = D :=
  one_mul D

/-- The two cut registers are the only header words in the prefix write set. -/
theorem row_keep (lay : Layout L m n a) (hn : 0 < n)
    (fr : SameOutside (rowWrites a m n) s u) (i : ℕ)
    (where_ : 240 ≤ i ∧ i ≤ 255 ∧ i ≠ 247 ∧ i ≠ 248 ∨
      257 ≤ i ∧ i < a.free ∨ afterRows a m n ≤ i) : u i = s i := by
  have := ProjectRows.free_high lay
  have := ProjectRows.cut_end a m hn
  have : a.free ≤ ProjectRows.q a m n 0 := by rw [ProjectRows.q_eq _ _ hn.le]; omega
  unfold afterRows at where_
  apply fr
  simp only [rowWrites, indexRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    ProjectRows.mem_writes]
  omega

theorem row_original (h : Start c L a X y D A t w s)
    (fr : SameOutside (rowWrites a m n) s u) (head : Header c L m n D a n u) :
    Original c L a X y D s u := by
  have keep := row_keep h.layout h.pos fr
  have high : ∀ i, 257 ≤ i → i < a.free → u i = s i :=
    fun i lo hi => keep i (.inr (.inl ⟨lo,hi⟩))
  refine ⟨⟨?_, high⟩, head, packed_of_high h.layout h.packed high⟩
  intro i lo hi
  by_cases x : i = 247
  · subst i
    exact head.index.trans h.header.index.symm
  by_cases y : i = 248
  · subst i
    exact head.left.trans h.header.left.symm
  exact keep i (.inl ⟨lo, hi, x, y⟩)

/-- The restored header and the five live transpose registers are sufficient
to call the identity writer. In particular the scale in 235 is exactly D. -/
structure RowResult (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (A : Basis m n) (s u : Memory) : Prop extends Original c L a X y D s u where
  entry : BatchSetup.Entry (rowBase a m n) (afterRows a m n) n D (rows X) A u

theorem row_result (h : Start c L a X y D A t w s)
    (out : ProjectRows.Output a X y D 0 v) (last : SameOutside indexRegs v u)
    (fr : SameOutside (rowWrites a m n) s u) (head : Header c L m n D a n u) :
    RowResult c L a X y D A s u := by
  have hi := row_high h.layout
  have mat := out.table
  rw [zero_rows] at mat
  have den := out.denom
  rw [zero_scale] at den
  have clean : Guest.Clean (afterRows a m n) u := by
    intro i top
    rw [row_keep h.layout h.pos fr i (.inr (.inr top))]
    have := rows_end a m n
    have := rowBase_eq a m n
    exact h.clean i (by omega)
  have keep := index_keep last
  refine ⟨row_original h fr head,
    ⟨⟨(keep _ (by decide) (by decide)).trans out.rows,
      (keep _ (by decide) (by decide)).trans out.cols,
      (keep _ (by decide) (by decide)).trans out.base,
      (keep _ (by decide) (by decide)).trans den,
      (keep _ (by decide) (by decide)).trans out.next, head.rank⟩,
      h.pos.trans_le h.rank, h.pos, le_rfl, h.full, hi, rows_end .., ?_, h.rep.pos,
      fun i j => h.rep.entry i j, clean⟩⟩
  intro i j
  exact (keep _ (by omega) (by omega)).trans (mat i j)

theorem project_fits (a : Bases) (m n w : ℕ) :
    (ProjectRows.window a m n 0 w).hi ≤ (window a m n w).hi ∧
    (ProjectRows.window a m n 0 w).width ≤ (window a m n w).width :=
  ⟨after_le .., (Nat.le_add_right ..).trans (Nat.le_add_right ..)⟩

/-- Exact count, including the two paid transfers on each side of the
132-instruction library code. No hypothesis on the previous low scratch. -/
theorem row_exact (h : Start c L a X y D A t w s) :
    ∃ u, ExactRun (window a m n w) rowText s u (rowTicks m n) (rowWrites a m n) ∧
      RowResult c L a X y D A s u := by
  have room : 257 < (window a m n w).hi :=
    (row_high h.layout).trans_le ((Nat.le_add_right ..).trans
      ((rows_end a m n).trans (after_le ..)))
  have rank : n ≤ (window a m n w).hi := by
    have endRows := after_le a m n w
    rw [afterRows_eq] at endRows
    exact (Nat.le_add_left ..).trans endRows
  obtain ⟨b, pre, head⟩ := save_exact h.header room rank
  have inp := packed_of_high (u := b) h.layout h.packed
    (fun i hi _ => index_keep pre.frame i (by omega) (by omega))
  obtain ⟨d, call, out⟩ := ProjectRows.exact_run head h.layout inp h.pos h.rank
    (h.rep.independent h.full) h.small h.denBits
  have middle := ProjectRows.preserved h.layout h.pos call.frame
  obtain ⟨u, post, restored⟩ := restore_exact (middle.header head) room rank
  have wide := project_fits a m n w
  have path := join pre (join (enlarge_window call wide.1 wide.2) post)
  exact ⟨u, path, row_result h out post.frame path.frame restored⟩

theorem row_runs (h : Start c L a X y D A t w s) :
    Runs (window a m n w) rowText s (rowTicks m n) (rowWrites a m n)
      (RowResult c L a X y D A s) ∧ PrefixIn rowText s (rowTicks m n) (rowWrites a m n) := by
  obtain ⟨_, path, out⟩ := row_exact h
  exact ⟨path.runs out, path.writes⟩

#print axioms Original.keep
#print axioms row_original
#print axioms project_fits
#print axioms zero_rows
#print axioms zero_scale
#print axioms row_keep
#print axioms row_result
#print axioms row_exact
#print axioms row_runs

end CVPRelease.BasisGrid
