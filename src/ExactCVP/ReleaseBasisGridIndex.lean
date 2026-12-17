import ExactCVP.ReleaseBasisGridCode

/-! # Paid change of cut and restoration of the flag header -/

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

/-- All hypotheses about a completed flag. The matrix A is the one
represented by the current integer columns, independently of their history. -/
structure Start (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (A : Basis m n) (t : Fin m → ℚ) (w : ℕ) (s : Memory) : Prop where
  header : Header c L m n D a n s
  layout : Layout L m n a
  packed : GramRAM.Packed s a.cols X y
  clean : Guest.Clean a.free s
  rep : GramRebase.Represents X y D A t
  full : LinearIndependent ℚ A.col
  pos : 0 < n
  small : GramRAM.Small w X y
  denBits : bits D ≤ w

theorem Start.rank (h : Start c L a X y D A t w s) : n ≤ m :=
  ShortBits.rank_le_rows A h.full

theorem Start.bound (h : Start c L a X y D A t w s) : Grid.entryBits A ≤ w :=
  entry_bound h.rep h.small h.denBits

/-- Equality on the entire flag and the caller's high allocation, including
word 257 and all padding between live arrays. -/
structure Preserved (a : Bases) (s u : Memory) : Prop where
  registers : ∀ i, 240 ≤ i → i ≤ 255 → u i = s i
  high : ∀ i, 257 ≤ i → i < a.free → u i = s i

theorem Preserved.trans (f : Preserved a s u) (h : Preserved a u v) : Preserved a s v :=
  ⟨fun i lo hi => (h.registers i lo hi).trans (f.registers i lo hi),
    fun i lo hi => (h.high i lo hi).trans (f.high i lo hi)⟩

theorem Preserved.change (fr : Preserved a s u) (lay : Layout L m n a)
    (U : Tiny.Change n) (h : Edge.TableAt s a.change U) : Edge.TableAt u a.change U := by
  intro i j
  have := Edge.flat_bound i j
  have := lay.changeHigh
  have := lay.transformation
  exact (fr.high _ (by omega) (by omega)).trans (h i j)

theorem packed_of_high (lay : Layout L m n a) (h : GramRAM.Packed s a.cols X y)
    (keep : ∀ i, 257 ≤ i → i < a.free → u i = s i) : GramRAM.Packed u a.cols X y := by
  intro j hj i
  have := lay.colsHigh
  have := lay.matrix
  have := lay.transformation
  have := Nat.mul_le_mul_right m hj
  exact (keep _ (by omega) (by omega)).trans (h j hj i)

theorem reindex {k l : ℕ} (header : Header c L m n D a k s)
    (keep : ∀ i, 240 ≤ i → i ≤ 255 → i ≠ 247 → i ≠ 248 → u i = s i)
    (index : u 247 = (l : ℤ)) (left : u 248 = ((n-l : ℕ) : ℤ)) :
    Header c L m n D a l u := by
  constructor
  all_goals first
    | exact index
    | exact left
    | rw [keep _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first
    | exact header.rank | exact header.rows | exact header.length | exact header.den
    | exact header.cols | exact header.change | exact header.next | exact header.main
    | exact header.source | exact header.divisor | exact header.saving | exact header.width
    | exact header.one | exact header.zero

theorem Preserved.header {k : ℕ} (fr : Preserved a s u) (h : Header c L m n D a k s) :
    Header c L m n D a k u :=
  reindex h (fun i lo hi _ _ => fr.registers i lo hi)
    ((fr.registers _ (by decide) (by decide)).trans h.index)
    ((fr.registers _ (by decide) (by decide)).trans h.left)

theorem index_keep (fr : SameOutside indexRegs s u) (i : ℕ)
    (h : i ≠ 247) (k : i ≠ 248) : u i = s i :=
  fr i (by simp [indexRegs, h, k])

theorem save_exact (header : Header c L m n D a n s)
    (room : 257 < W.hi) (rank : n ≤ W.hi) :
    ∃ u, ExactRun W (block saveOps) s u 2 indexRegs ∧ Header c L m n D a 0 u := by
  have hn : addressBits n ≤ (W.env 0).width := address_word rank
  have safe : safeBlock W saveOps s := by
    simp [saveOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses,
      header.index, header.zero, hn]
    omega
  have wr : writesIn indexRegs saveOps s := by simp [saveOps, writesIn, lower, writeAddress, indexRegs]
  have path := ExactRun.ofBlock saveOps safe wr
  refine ⟨_, path, reindex header (fun i _ _ => index_keep path.frame i) ?_ ?_⟩ <;>
    simp [saveOps, evalBlock, lower, eval, Finsupp.update_apply, header.index, header.zero]

theorem restore_exact (header : Header c L m n D a 0 s)
    (room : 257 < W.hi) (rank : n ≤ W.hi) :
    ∃ u, ExactRun W (block restoreOps) s u 2 indexRegs ∧ Header c L m n D a n u := by
  have hn : addressBits n ≤ (W.env 0).width := address_word rank
  have safe : safeBlock W restoreOps s := by
    simp [restoreOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses,
      header.left, header.zero, hn]
    omega
  have wr : writesIn indexRegs restoreOps s := by
    simp [restoreOps, writesIn, lower, writeAddress, indexRegs]
  have path := ExactRun.ofBlock restoreOps safe wr
  refine ⟨_, path, reindex header (fun i _ _ => index_keep path.frame i) ?_ ?_⟩ <;>
    simp [restoreOps, evalBlock, lower, eval, Finsupp.update_apply, header.left, header.zero]

/-- Compose exact returns without losing their separate prefix write sets. -/
theorem join {p q : Text} {i j : ℕ} {E F : Finset ℕ}
    (h : ExactRun W p s u i E) (k : ExactRun W q u v j F) :
    ExactRun W (.seq p q) s v (i+j) (E ∪ F) :=
  ⟨h.steps.seq k.steps, h.frame.union_trans k.frame, prefixIn_seq h.steps h.writes k.writes⟩

theorem enlarge_window {V : Window} {p : Text} {i : ℕ} {E : Finset ℕ}
    (h : ExactRun W p s u i E) (hi : W.hi ≤ V.hi) (wide : W.width ≤ V.width) :
    ExactRun V p s u i E :=
  ⟨Decode.widen h.steps hi wide, h.frame, h.writes⟩

#print axioms Preserved.trans
#print axioms packed_of_high
#print axioms reindex
#print axioms Preserved.header
#print axioms index_keep
#print axioms join
#print axioms Start.rank
#print axioms Start.bound
#print axioms Preserved.change
#print axioms save_exact
#print axioms restore_exact
#print axioms enlarge_window

end CVPRelease.BasisGrid
