import ExactCVP.ReleaseSparsePairsMaterialize

/-!
# Physical answer retrieval

The cursor for the answer is prepared before the test. It survives scoring.
Selection supplies the ID in 33. A multiply and an add form the source pointer.
On the empty path a literal zero is stored at each position instead.
-/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM (Traced)
open Chunks (blockLog indirect)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {p q c : ℕ} {Z : IntTable c n} {z : Coeff n}

def answerInitWrites : Finset ℕ := {40,41,52,53}
def copyWrites (p n : ℕ) := insert 50 (loopWrites p n)
def emptyInitWrites : Finset ℕ := {28,31,33,220}
def emptyWrites (p n : ℕ) := emptyInitWrites ∪ loopWrites p n

theorem mem_copyWrites {j : ℕ} :
    j ∈ copyWrites p n ↔ ((41 ≤ j ∧ j < 51) ∨ j = 52 ∨ j = 53 ∨ j = 256) ∨
      (p ≤ j ∧ j < p+n) := by
  rw [copyWrites, Finset.mem_insert, mem_loopWrites]
  omega

theorem answer_init (room : Region W p n) (dest : s 206 = (p : ℤ)) (stride : s 211 = (n : ℤ)) :
    ∃ a, ExactRun W (block answerOps) s a 4 answerInitWrites ∧ Cursor p n 0 a := by
  have endp := room.finish
  have low := room.high
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word room.size
  have wp : LinftySVP.Algorithm.addressBits p ≤ (W.env 0).width := address_word (by omega)
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : LinftySVP.Algorithm.bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W answerOps s := by
    simp [answerOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      stride, dest, one, zero, wp, wn]
    omega
  have writes : writesIn answerInitWrites answerOps s := by
    simp [answerOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      answerInitWrites]
  refine ⟨_, ExactRun.ofBlock answerOps safe writes, ?_⟩
  constructor <;> simp [answerOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, stride, dest]

theorem source_exact (i : Fin c) (sums : Region W q (c*n)) (count : c ≤ W.hi)
    (index : s 33 = (i.val : ℤ)) (base : s 214 = (q : ℤ)) (stride : s 211 = (n : ℤ)) :
    ∃ a, Traced W (block sourceOps) s a 2 {50} [none,none] ∧
      a 50 = ((q+i.val*n : ℕ) : ℤ) := by
  have room := sums.room
  have last := (sums.row i).finish
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word (by omega)
  have wq : LinftySVP.Algorithm.addressBits q ≤ (W.env 0).width := address_word (by omega)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wo : LinftySVP.Algorithm.bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W sourceOps s := by
    simp [sourceOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      index, base, stride, wi, wq, wn, wo]
    omega
  have writes : writesIn {50} sourceOps s := by
    simp [sourceOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock sourceOps safe writes, rfl,
    Observed.ops _ (by simp [sourceOps, Named.Op.lower]) rfl⟩, ?_⟩
  simp [sourceOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, index, base, stride]

def fetchLog (q : ℕ) (z : Coeff n) (j : Fin n) : Log :=
  [none, some (.read (q+j.val) (z j))]

theorem fetch_exact (src : Region W q n) (dest : Region W p n)
    (dis : Disjoint (rg q n) (rg p n)) (base : s 50 = (q : ℤ))
    (data : RowAt s q z) (fit : Fits (W.env 0).width z) :
    Produces W (block copyOps) 2 p z (fetchLog q z) s := by
  intro j a fr idx
  obtain ⟨lo, hi⟩ := src.atIndex j
  have start := dest.high
  have ptr := (fr 50 (by rw [mem_loopWrites]; omega)).trans base
  have free := Finset.disjoint_left.mp dis (show q+j.val ∈ rg q n from mem_rg.mpr (by omega))
  rw [mem_rg] at free
  have read := (fr (q+j.val) (by rw [mem_loopWrites]; omega)).trans (data j)
  have wq : LinftySVP.Algorithm.addressBits q ≤ (W.env 0).width := address_word (by omega)
  have wj : LinftySVP.Algorithm.addressBits j.val ≤ (W.env 0).width := address_word (by omega)
  have wa : LinftySVP.Algorithm.bits ((q : ℤ)+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((q : ℤ)+j.val).toNat = q+j.val := by omega
  have ne : q+j.val ≠ 42 := by omega
  have safe : safeBlock W copyOps a := by
    simp [copyOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      ptr, idx, eff, ne, read, wq, wj, wa, fit j]
    omega
  have writes : writesIn temps copyOps a := by
    simp [copyOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_temps]
  refine ⟨_, ⟨ExactRun.ofBlock copyOps safe writes, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [copyOps, Named.Op.lower])
    simp [copyOps, fetchLog, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply, ptr, idx, eff, ne, read]
  · simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, ptr, idx, eff, ne, read]

def copyLog (p q : ℕ) (z : Coeff n) : Log := [none,none] ++ writerLog p z (fetchLog q z)

theorem copy_exact (i : Fin c) (sums : Region W q (c*n)) (dest : Region W p n)
    (dis : Disjoint (rg q (c*n)) (rg p n)) (count : c ≤ W.hi)
    (index : s 33 = (i.val : ℤ)) (base : s 214 = (q : ℤ)) (stride : s 211 = (n : ℤ))
    (data : TableAt s q Z) (fit : Fits (W.env 0).width (Z i)) (cur : Cursor p n 0 s) :
    ∃ a, Traced W copyText s a (copyTicks n) (copyWrites p n) (copyLog p (q+i.val*n) (Z i)) ∧
      Cursor p 0 n a ∧ RowAt a p (Z i) ∧ a 50 = ((q+i.val*n : ℕ) : ℤ) ∧ a ctl = 1 := by
  obtain ⟨a, first, ptr⟩ := source_exact i sums count index base stride
  have high := sums.high
  have init : Cursor p n 0 a :=
    ⟨(first.frame _ (by decide)).trans cur.one, (first.frame _ (by decide)).trans cur.count,
      (first.frame _ (by decide)).trans cur.index, (first.frame _ (by decide)).trans cur.dest⟩
  have read : RowAt a (q+i.val*n) (Z i) := fun j =>
    (first.frame _ (by rw [Finset.mem_singleton]; omega)).trans (data i j)
  obtain ⟨b, loop, done, vals, last⟩ := writer_exact dest.high dest.finish fit
    (fetch_exact (sums.row i) dest (row_disjoint dis i) ptr read fit) (fun _ => rfl) init
  have sub : ({50} : Finset ℕ) ⊆ copyWrites p n := Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self ..)
  have free : 50 ∉ loopWrites p n := by
    have := dest.high
    rw [mem_loopWrites]
    omega
  exact ⟨b, (first.enlarge sub).seq (loop.enlarge (Finset.subset_insert ..)), done,
    vals, (loop.frame _ free).trans ptr, last⟩

theorem copy_order (p q : ℕ) (z : Coeff n) :
    ScoreRAM.stores (copyLog p q z) = List.ofFn (fun i => (p+i.val,z i)) := by
  rw [copyLog, ScoreRAM.stores_append, writer_order]
  · rfl
  · intro i
    rfl

#print axioms copy_exact
#print axioms copy_order

end CVPRelease.SparsePairs
