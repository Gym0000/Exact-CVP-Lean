import ExactCVP.ReleaseSignedPrice
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseChunks

/-! # A strided row copy with a reverse coordinate countdown

The outer loop uses 20–23 and preserves the original row count in 202.
The inner loop owns 24–29 and control. Both physical row bases are
computed anew, including on repeated rows of the last block.
-/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


/-- Scale the clamped source index and the ordinary destination index
by the common stride. Register 26 counts down from that stride. -/
def addressOps : Ops :=
  [.mul ⟨27, by decide⟩ ⟨22, by decide⟩ ⟨205, by decide⟩,
   .add ⟨27, by decide⟩ ⟨200, by decide⟩ ⟨27, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨23, by decide⟩ ⟨205, by decide⟩,
   .add ⟨28, by decide⟩ ⟨201, by decide⟩ ⟨28, by decide⟩,
   .mul ⟨26, by decide⟩ ⟨205, by decide⟩ ⟨20, by decide⟩]

def transferOps : Ops :=
  [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨20, by decide⟩,
   .add ⟨24, by decide⟩ ⟨27, by decide⟩ ⟨26, by decide⟩,
   .load ⟨24, by decide⟩ ⟨24, by decide⟩,
   .add ⟨29, by decide⟩ ⟨28, by decide⟩ ⟨26, by decide⟩,
   .store ⟨29, by decide⟩ ⟨24, by decide⟩]

def rowText : Text :=
  .seq (block addressOps) (.whilePos ⟨26, by decide⟩ (block transferOps))

def rowTicks (d : ℕ) := 5 + (d*(5+3)+3)
def rowWrites (q d : ℕ) := (rg 24 6 ∪ {256}) ∪ rg q d

theorem mem_rowWrites {i q d : ℕ} :
    i ∈ rowWrites q d ↔ ((24 ≤ i ∧ i < 30) ∨ i = 256) ∨ q ≤ i ∧ i < q+d := by
  simp only [rowWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]

variable {W : Window} {m u : Memory} {p q d r s n : ℕ} {x : Fin d → ℤ}

structure RowRegs (p q n : ℕ) (m : Memory) : Prop where
  one : m 20 = 1
  count : m 26 = (n : ℤ)
  src : m 27 = (p : ℤ)
  dst : m 28 = (q : ℤ)

theorem address_exact (room : 256 < W.hi) (hr : r ≤ W.hi) (hs : s ≤ W.hi)
    (hp : p+r*d+d ≤ W.hi) (hq : q+s*d+d ≤ W.hi)
    (one : m 20 = 1) (ri : m 22 = (r : ℤ)) (si : m 23 = (s : ℤ))
    (src : m 200 = (p : ℤ)) (dim : m 205 = (d : ℤ)) (dst : m 201 = (q : ℤ)) :
    ∃ u, ExactRun W (block addressOps) m u 5 (rg 24 6) ∧
      RowRegs (p+r*d) (q+s*d) d u := by
  have wr : addressBits r ≤ (W.env 0).width := address_word hr
  have ws : addressBits s ≤ (W.env 0).width := address_word hs
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wx : bits ((r : ℤ)*d) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wy : bits ((s : ℤ)*d) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W addressOps m := by
    simp [addressOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, one, ri, si, src, dim, dst, wr, ws, wp, wq,
      wd, wx, wy, w1]
    omega
  have writes : writesIn (rg 24 6) addressOps m := by
    simp [addressOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  constructor <;> simp [addressOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    one, ri, si, src, dim, dst]

/-- One unrestricted overwrite. Only the transferred signed word needs a
payload bound, independently of the old contents at the destination. -/
theorem transfer_exact {v : ℤ} (lo : 256 < p) (high : 256 < q)
    (hp : p+n < W.hi) (hq : q+n < W.hi) (args : RowRegs p q (n+1) m)
    (word : m (p+n) = v) (wide : bits v ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block transferOps) m u 5 (insert (q+n) (rg 24 6)) ∧
      RowRegs p q n u ∧ u (q+n) = v := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wc : bits ((n : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wa : bits ((p : ℤ)+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hp.le
  have wb : bits ((q : ℤ)+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hq.le
  have a : ((p : ℤ)+n).toNat = p+n := by omega
  have b : ((q : ℤ)+n).toNat = q+n := by omega
  have ne : p+n ≠ 24 ∧ p+n ≠ 26 := by omega
  have out : 20 ≠ q+n ∧ 26 ≠ q+n ∧ 27 ≠ q+n ∧ 28 ≠ q+n := by omega
  have safe : safeBlock W transferOps m := by
    simp [transferOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, args.one, args.count, args.src, args.dst,
      wp, wq, wn, wc, w1, wa, wb, a, b, ne, word, wide]
    omega
  have writes : writesIn (insert (q+n) (rg 24 6)) transferOps m := by
    simp [transferOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      args.one, args.count, args.dst, b]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [transferOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.one,
      args.count, args.src, args.dst, a, b, ne, out, word]

#print axioms rowText
#print axioms transfer_exact

end CVPRelease.FullTile
