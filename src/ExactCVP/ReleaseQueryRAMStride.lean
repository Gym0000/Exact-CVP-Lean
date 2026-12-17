import ExactCVP.ReleaseQueryRAMArithmetic

/-! # Loading a contiguous signed row and a strided signed column -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

variable {x y : Vec n} {c : ℤ}

/-- Here p and q already include the offsets of the row and column. -/
structure Stride (W : Window) (p q n : ℕ) : Prop where
  leftHigh : 256 < p
  rightHigh : 256 < q
  leftEnd : p+n ≤ W.hi
  right : ∀ i : Fin n, q+i.val*n < W.hi

theorem Layout.stride (lay : Layout W p q r m n) (i : Fin m) (j : Fin n) :
    Stride W (p+i.val*n) (q+j.val) n := by
  refine ⟨lay.leftHigh.trans_le (Nat.le_add_right ..),
    lay.rightHigh.trans_le (Nat.le_add_right ..), ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Edge.row_end i n) p).trans lay.leftEnd
  · intro a
    have := Edge.flat_bound a j
    have := lay.rightEnd
    omega

structure Sources (p q : ℕ) (x y : Vec n) (s : Memory) : Prop where
  left : s 27 = (p : ℤ)
  right : s 28 = (q : ℤ)
  stride : s 231 = (n : ℤ)
  xs : Edge.RowAt s p x
  ys : ∀ i, s (q+i.val*n) = y i

theorem Sources.keep (h : Sources p q x y s) (lay : Stride W p q n)
    (fr : SameOutside Edge.edgeWrites s u) : Sources p q x y u := by
  have := lay.leftHigh
  have := lay.rightHigh
  refine ⟨(fr 27 (by decide)).trans h.left, (fr 28 (by decide)).trans h.right,
    (fr 231 (by decide)).trans h.stride, ?_, ?_⟩
  · exact fun i => (fr _ (by rw [Edge.mem_edgeWrites]; omega)).trans (h.xs i)
  · exact fun i => (fr _ (by rw [Edge.mem_edgeWrites]; omega)).trans (h.ys i)

/-- The two effective addresses are p+i and q+i*n. No destination or intermediate
register is assumed to be clean or already bounded. -/
theorem stride_exact (i : Fin n) (lay : Stride W p q n) (src : Sources p q x y s)
    (live : Edge.Live s (i.val+1) c)
    (hx : bits (x i) ≤ (W.env 0).width) (hy : bits (y i) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block strideOps) s u 6 Edge.edgeWrites ∧
      Edge.Live u i.val c ∧ u 23 = x i ∧ u 24 = y i := by
  have lp := lay.leftHigh
  have lq := lay.rightHigh
  have ep := lay.leftEnd
  have hp : p+i.val < W.hi := by omega
  have hq := lay.right i
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have mul : bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have ap : bits ((p : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hp.le
  have aq : bits ((q : ℤ)+i.val*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word hq.le
  have xp : ((p : ℤ)+i.val).toNat = p+i.val := by omega
  have yq : ((q : ℤ)+i.val*n).toNat = q+i.val*n := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
  have p21 : p+i.val ≠ 21 := by omega
  have p23 : p+i.val ≠ 23 := by omega
  have p24 : p+i.val ≠ 24 := by omega
  have q21 : q+i.val*n ≠ 21 := by omega
  have q23 : q+i.val*n ≠ 23 := by omega
  have q24 : q+i.val*n ≠ 24 := by omega
  have safe : safeBlock W strideOps s := by
    simp [strideOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, live.one, live.count, src.left,
      src.right, src.stride, xp, yq, p21, p23, p24, q21, q23, q24, src.xs i, src.ys i,
      wp, wq, wn, wi, wc, mul, ap, aq, hx, hy]
    omega
  have wr : writesIn Edge.edgeWrites strideOps s := by
    simp [strideOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, writeAddress, Edge.mem_edgeWrites]
  refine ⟨_, ExactRun.ofBlock strideOps safe wr, ⟨?_,?_,?_⟩, ?_, ?_⟩ <;>
    simp [strideOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, eval, Finsupp.update_apply,
      live.one, live.count, live.acc, src.left, src.right, src.stride, xp, yq,
      p21, p23, p24, q21, q23, q24, src.xs i, src.ys i]

#print axioms stride_exact

end CVPRelease.QueryRAM
