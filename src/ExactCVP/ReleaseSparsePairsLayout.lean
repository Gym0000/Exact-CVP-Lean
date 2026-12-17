import ExactCVP.ReleaseSparsePairsWriter

/-! # Address ranges, physical arguments and regions preserved by materialization -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

/-- The endpoint is exclusive. Empty buffers are allowed at the window limit. -/
structure Region (W : Window) (p d : ℕ) : Prop where
  high : 258 ≤ p
  finish : p+d ≤ W.hi

variable {p q d c : ℕ}
variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

theorem Region.room (r : Region W p d) : 256 < W.hi := by
  obtain ⟨_,_⟩ := r
  omega

theorem Region.size (r : Region W p d) : d ≤ W.hi := (Nat.le_add_left ..).trans r.finish

theorem Region.atIndex (r : Region W p d) (i : Fin d) :
    258 ≤ p+i.val ∧ p+i.val < W.hi :=
  ⟨r.high.trans (Nat.le_add_right ..), (Nat.add_lt_add_left i.isLt _).trans_le r.finish⟩

theorem Region.row (r : Region W p (c*n)) (i : Fin c) : Region W (p+i.val*n) n := by
  refine ⟨r.high.trans (Nat.le_add_right ..), ?_⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) p).trans r.finish

theorem row_disjoint (free : Disjoint (rg p (c*n)) (rg q d)) (i : Fin c) :
    Disjoint (rg (p+i.val*n) n) (rg q d) := by
  apply Disjoint.mono_left _ free
  intro j hj
  rw [mem_rg] at hj ⊢
  have := Edge.row_end i n
  omega

/-- Sizes of the two count operands matter even if the stride and product
are both zero. Only their bit lengths, not their values, need fit the word. -/
structure PairLayout (W : Window) (D : Bases) (u v n : ℕ) : Prop where
  left : Region W D.x (u*n)
  right : Region W D.y (v*n)
  shift : Region W D.shift n
  sums : Region W D.sums (u*v*n)
  xFree : Disjoint (rg D.x (u*n)) (rg D.sums (u*v*n))
  yFree : Disjoint (rg D.y (v*n)) (rg D.sums (u*v*n))
  hFree : Disjoint (rg D.shift n) (rg D.sums (u*v*n))
  uBits : LinftySVP.Algorithm.addressBits u ≤ (W.env 0).width
  vBits : LinftySVP.Algorithm.addressBits v ≤ (W.env 0).width
  count : u*v ≤ W.hi

structure PairArgs (D : Bases) (u v n : ℕ) (s : LinftySVP.Algorithm.Memory) : Prop where
  leftCount : s 200 = (u : ℤ)
  rightCount : s 201 = (v : ℤ)
  left : s 203 = (D.x : ℤ)
  right : s 204 = (D.y : ℤ)
  shift : s 205 = (D.shift : ℤ)
  stride : s 211 = (n : ℤ)
  dest : s 214 = (D.sums : ℤ)

structure PairInput (D : Bases) (X : IntTable u n) (Y : IntTable v n) (h : Coeff n)
    (s : LinftySVP.Algorithm.Memory) : Prop where
  args : PairArgs D u v n s
  left : TableAt s D.x X
  right : TableAt s D.y Y
  shift : RowAt s D.shift h

def pairWrites (D : Bases) (c n : ℕ) := insert 40 (insert 215 (loopWrites D.sums (c*n)))

theorem mem_pairWrites {r : ℕ} :
    r ∈ pairWrites D c n ↔
      ((40 ≤ r ∧ r < 50) ∨ r = 52 ∨ r = 53 ∨ r = 215 ∨ r = 256) ∨
        (D.sums ≤ r ∧ r < D.sums+c*n) := by
  rw [pairWrites, Finset.mem_insert, Finset.mem_insert, mem_loopWrites]
  omega

theorem pair_sub : loopWrites D.sums (c*n) ⊆ pairWrites D c n :=
  (Finset.subset_insert ..).trans (Finset.subset_insert ..)

theorem pair_low (fr : SameOutside (pairWrites D c n) s a) (high : 258 ≤ D.sums)
    (r : ℕ) (lo : 200 ≤ r) (hi : r ≤ 216) (ne : r ≠ 215) : a r = s r :=
  fr _ (by rw [mem_pairWrites]; omega)

theorem pair_read (fr : SameOutside (pairWrites D c n) s a) (high : 258 ≤ p)
    (free : Disjoint (rg p d) (rg D.sums (c*n))) {x : Fin d → ℤ} (read : RowAt s p x) :
    RowAt a p x := by
  intro i
  have sep := Finset.disjoint_left.mp free (show p+i.val ∈ rg p d from mem_rg.mpr (by omega))
  rw [mem_rg] at sep
  exact (fr _ (by rw [mem_pairWrites]; omega)).trans (read i)

theorem PairInput.keep (input : PairInput D X Y h s) (lay : PairLayout W D u v n)
    (fr : SameOutside (pairWrites D (u*v) n) s a) : PairInput D X Y h a := by
  have low := pair_low fr lay.sums.high
  refine ⟨⟨(low 200 (by decide) (by decide) (by decide)).trans input.args.leftCount,
    (low 201 (by decide) (by decide) (by decide)).trans input.args.rightCount,
    (low 203 (by decide) (by decide) (by decide)).trans input.args.left,
    (low 204 (by decide) (by decide) (by decide)).trans input.args.right,
    (low 205 (by decide) (by decide) (by decide)).trans input.args.shift,
    (low 211 (by decide) (by decide) (by decide)).trans input.args.stride,
    (low 214 (by decide) (by decide) (by decide)).trans input.args.dest⟩, ?_, ?_,
    pair_read fr lay.shift.high lay.hFree input.shift⟩
  · exact Edge.tableAt_iff_flat.mpr (pair_read fr lay.left.high lay.xFree
      (Edge.tableAt_iff_flat.mp input.left))
  · exact Edge.tableAt_iff_flat.mpr (pair_read fr lay.right.high lay.yFree
      (Edge.tableAt_iff_flat.mp input.right))

def flat (Z : IntTable c n) (k : Fin (c*n)) := Z k.divNat k.modNat

/-- The input addresses and transferred signed values, in instruction order. -/
def readLog (x y z : ℕ) (a b c : ℤ) : Log :=
  [some (.read x a), some (.read y b), some (.read z c), none, none]

def sumLog (D : Bases) (X : IntTable u n) (Y : IntTable v n) (h : Coeff n)
    (k : Fin (u*v*n)) : Log :=
  let i := k.divNat.divNat
  let j := k.divNat.modNat
  let l := k.modNat
  List.replicate 13 none ++ readLog (D.x+i.val*n+l.val) (D.y+j.val*n+l.val)
    (D.shift+l.val) (X i l) (Y j l) (h l)

def pairLog (D : Bases) (X : IntTable u n) (Y : IntTable v n) (h : Coeff n) : Log :=
  List.replicate 5 none ++ writerLog D.sums (flat (rows X Y h)) (sumLog D X Y h)

theorem pair_order (D : Bases) (X : IntTable u n) (Y : IntTable v n) (h : Coeff n) :
    ScoreRAM.stores (pairLog D X Y h) =
      List.ofFn (fun k => (D.sums+k.val, flat (rows X Y h) k)) := by
  rw [pairLog, ScoreRAM.stores_append, writer_order]
  · rfl
  · intro k
    rfl

#print axioms pair_order
#print axioms PairInput.keep

end CVPRelease.SparsePairs
