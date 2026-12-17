import ExactCVP.ReleaseSparsePairsGuard

/-! # Whole-search ABI and immutable input regions -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {c p d j : ℕ} {M : IntTable m n} {t : Fin m → ℤ}

/-- The only high addresses the complete caller can write. -/
def outputs (D : Bases) (c n : ℕ) :=
  rg D.sums (c*n) ∪ rg D.scores c ∪ rg D.answer n

def searchWrites (D : Bases) (c n : ℕ) := pairWrites D c n ∪ guardWrites D c n

theorem mem_searchWrites :
    j ∈ searchWrites D c n ↔
      ((20 ≤ j ∧ j < 38) ∨ (40 ≤ j ∧ j < 51) ∨ j = 52 ∨ j = 53 ∨
        j = 202 ∨ j = 215 ∨ j = 220 ∨ j = 256) ∨ j ∈ outputs D c n := by
  simp only [searchWrites, guardWrites, outputs, Finset.mem_union, mem_pairWrites,
    ScoreRAM.mem_selectWrites, mem_copyWrites, mem_rg]
  omega

theorem init_sub : answerInitWrites ⊆ pairWrites D c n := by
  intro r hr
  simp only [answerInitWrites, Finset.mem_insert, Finset.mem_singleton] at hr
  rw [mem_pairWrites]
  omega

/-- One high input within the window and disjoint from all three outputs.
Two or more such inputs may overlap. -/
structure Readable (W : Window) (D : Bases) (c n p d : ℕ) : Prop extends Region W p d where
  free : Disjoint (rg p d) (outputs D c n)

theorem Readable.sumsFree (r : Readable W D c n p d) :
    Disjoint (rg p d) (rg D.sums (c*n)) :=
  r.free.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)

theorem Readable.scoresFree (r : Readable W D c n p d) :
    Disjoint (rg p d) (rg D.scores c) :=
  r.free.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)

/-- All constraints are on addresses. There are no bounds on any prior
contents of a writable cell, or separation requirements between inputs. -/
structure Layout (W : Window) (D : Bases) (m n u v : ℕ) : Prop where
  left : Readable W D (u*v) n D.x (u*n)
  right : Readable W D (u*v) n D.y (v*n)
  shift : Readable W D (u*v) n D.shift n
  matrix : Readable W D (u*v) n D.matrix (m*n)
  target : Readable W D (u*v) n D.target m
  sums : Region W D.sums (u*v*n)
  scores : Region W D.scores (u*v)
  answer : Region W D.answer n
  sumsScores : Disjoint (rg D.sums (u*v*n)) (rg D.scores (u*v))
  sumsAnswer : Disjoint (rg D.sums (u*v*n)) (rg D.answer n)
  scoresAnswer : Disjoint (rg D.scores (u*v)) (rg D.answer n)

theorem Layout.pair (l : Layout W D m n u v)
    (hu : LinftySVP.Algorithm.addressBits u ≤ (W.env 0).width)
    (hv : LinftySVP.Algorithm.addressBits v ≤ (W.env 0).width) : PairLayout W D u v n :=
  ⟨l.left.toRegion, l.right.toRegion, l.shift.toRegion, l.sums, l.left.sumsFree,
    l.right.sumsFree, l.shift.sumsFree, hu, hv, l.scores.size⟩

theorem Layout.guard (l : Layout W D m n u v) : GuardLayout W D m n (u*v) :=
  ⟨⟨l.matrix.high, l.target.high, l.sums.high, l.scores.high,
    l.matrix.finish, l.target.finish, l.sums.finish, l.scores.finish,
    l.matrix.scoresFree, l.target.scoresFree, l.sumsScores⟩, l.answer, l.sumsAnswer, l.scoresAnswer⟩

theorem Layout.high (l : Layout W D m n u v) (hj : j ∈ outputs D (u*v) n) :
    258 ≤ j ∧ j < W.hi := by
  have := l.sums.high
  have := l.scores.high
  have := l.answer.high
  have := l.sums.finish
  have := l.scores.finish
  have := l.answer.finish
  simp only [outputs, Finset.mem_union, mem_rg] at hj
  omega

/-- Preservation includes addresses outside the window and the unused word 257. -/
theorem high_frame (fr : SameOutside (searchWrites D c n) s a) (high : 256 < j)
    (away : j ∉ outputs D c n) : a j = s j := by
  apply fr
  rw [mem_searchWrites]
  exact not_or.mpr ⟨by omega, away⟩

theorem Readable.keep (r : Readable W D c n p d) (fr : SameOutside (searchWrites D c n) s a)
    {z : Coeff d} (data : RowAt s p z) : RowAt a p z := by
  intro i
  have mem : p+i.val ∈ rg p d := mem_rg.mpr (by omega)
  have hi := r.high
  exact (high_frame fr (by omega) (Finset.disjoint_left.mp r.free mem)).trans (data i)

theorem Readable.table (r : Readable W D c n p (d*n))
    (fr : SameOutside (searchWrites D c n) s a) {Z : IntTable d n} (data : TableAt s p Z) :
    TableAt a p Z :=
  Edge.tableAt_iff_flat.mpr (r.keep fr (Edge.tableAt_iff_flat.mp data))

/-- Registers 200 and 201 hold the actual unsigned lengths. No initial
condition is imposed on the product register 215 or on the minimum. -/
structure Args (D : Bases) (m n u v : ℕ) (s : LinftySVP.Algorithm.Memory) : Prop
    extends PairArgs D u v n s where
  answer : s 206 = (D.answer : ℤ)
  dim : s 210 = (m : ℤ)
  matrix : s 212 = (D.matrix : ℤ)
  target : s 213 = (D.target : ℤ)
  scores : s 216 = (D.scores : ℤ)

structure Input (D : Bases) (M : IntTable m n) (t : Fin m → ℤ) (X : IntTable u n)
    (Y : IntTable v n) (h : Coeff n) (s : LinftySVP.Algorithm.Memory) : Prop where
  args : Args D m n u v s
  left : TableAt s D.x X
  right : TableAt s D.y Y
  shift : RowAt s D.shift h
  matrix : TableAt s D.matrix M
  target : RowAt s D.target t

theorem Input.pair (input : Input D M t X Y h s) : PairInput D X Y h s :=
  ⟨input.args.toPairArgs, input.left, input.right, input.shift⟩

theorem Args.keep (args : Args D m n u v s) (lay : Layout W D m n u v)
    (fr : SameOutside (searchWrites D (u*v) n) s a) : Args D m n u v a := by
  have low (r : ℕ) (hr : r ∈ ({200,201,203,204,205,206,210,211,212,213,214,216} : Finset ℕ)) :
      a r = s r := by
    apply fr
    rw [mem_searchWrites]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    exact not_or.mpr ⟨by omega, fun bad => by have := (lay.high bad).1; omega⟩
  exact ⟨⟨(low 200 (by decide)).trans args.leftCount, (low 201 (by decide)).trans args.rightCount,
    (low 203 (by decide)).trans args.left, (low 204 (by decide)).trans args.right,
    (low 205 (by decide)).trans args.shift, (low 211 (by decide)).trans args.stride,
    (low 214 (by decide)).trans args.dest⟩, (low 206 (by decide)).trans args.answer,
    (low 210 (by decide)).trans args.dim, (low 212 (by decide)).trans args.matrix,
    (low 213 (by decide)).trans args.target, (low 216 (by decide)).trans args.scores⟩

theorem Input.keep (input : Input D M t X Y h s) (lay : Layout W D m n u v)
    (fr : SameOutside (searchWrites D (u*v) n) s a) : Input D M t X Y h a :=
  ⟨input.args.keep lay fr, lay.left.table fr input.left, lay.right.table fr input.right,
    lay.shift.keep fr input.shift, lay.matrix.table fr input.matrix, lay.target.keep fr input.target⟩

theorem Input.table (input : Input D M t X Y h s) (count : s 215 = ((u*v : ℕ) : ℤ))
    (sums : TableAt s D.sums (rows X Y h)) :
    ScoreRAM.TableInput D.matrix D.target D.sums D.scores M t (rows X Y h) s :=
  ⟨⟨⟨input.args.dim, input.args.stride, input.args.matrix, input.args.target, input.args.dest⟩,
    count, input.args.scores⟩, input.matrix, input.target, sums⟩

#print axioms high_frame
#print axioms Input.keep

end CVPRelease.SparsePairs
