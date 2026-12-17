import ExactCVP.ReleaseSparsePairsAnswer

/-! # Empty product with arbitrary destination contents and no indirect read -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {p q r : ℕ}

theorem empty_init (rq : Region W q 0) (rr : Region W r 0)
    (base : s 214 = (q : ℤ)) (out : s 216 = (r : ℤ)) (one : s 40 = 1) :
    ∃ a, Traced W (block emptyOps) s a 4 emptyInitWrites (List.replicate 4 none) ∧
      a 28 = (q : ℤ) ∧ a 31 = (r : ℤ) ∧ a 33 = 0 ∧ a 220 = 0 := by
  have room := rq.room
  have wq : LinftySVP.Algorithm.addressBits q ≤ (W.env 0).width := address_word rq.finish
  have wr : LinftySVP.Algorithm.addressBits r ≤ (W.env 0).width := address_word rr.finish
  have w1 : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w0 : LinftySVP.Algorithm.bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W emptyOps s := by
    simp [emptyOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      base, out, one, wq, wr, w1, w0]
    omega
  have writes : writesIn emptyInitWrites emptyOps s := by
    simp [emptyOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      emptyInitWrites]
  refine ⟨_, ⟨ExactRun.ofBlock emptyOps safe writes, rfl,
    Observed.ops _ (by simp [emptyOps, Named.Op.lower]) rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [emptyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, base, out, one]

theorem zero_exact (dest : Region W p n) :
    Produces W (block zeroOps) 1 p (0 : Coeff n) (fun _ => [none]) s := by
  intro _ a _ _
  have room := dest.room
  have w0 : LinftySVP.Algorithm.bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W zeroOps a := by
    simp [zeroOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      operands, memoryAddresses, w0]
    omega
  have writes : writesIn temps zeroOps a := by
    simp [zeroOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_temps]
  refine ⟨_, ⟨ExactRun.ofBlock zeroOps safe writes, rfl,
    Observed.ops _ (by simp [zeroOps, Named.Op.lower]) rfl⟩, ?_⟩
  simp [zeroOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval]

def emptyLog (p n : ℕ) : Log :=
  List.replicate 4 none ++ writerLog p (0 : Coeff n) (fun _ => [none])

theorem empty_order (p n : ℕ) :
    ScoreRAM.stores (emptyLog p n) = List.ofFn (fun i : Fin n => (p+i.val, (0 : ℤ))) := by
  rw [emptyLog, ScoreRAM.stores_append, writer_order]
  · rfl
  · intro i
    rfl

theorem empty_no_reads (p n q : ℕ) (x : ℤ) : some (.read q x) ∉ emptyLog p n := by
  have no : (none : Option Chunks.Access) ≠ some (.read q x) := by simp
  have all : ∀ a ∈ emptyLog p n, a ≠ some (.read q x) := by
    rw [emptyLog, writerLog, List.forall_mem_append]
    refine ⟨by simp, Edge.loopLog_all no ?_ _ _⟩
    intro i
    simp [roundLog, putLog]
  exact fun h => all _ h rfl

theorem empty_exact (dest : Region W p n) (rq : Region W q 0) (rr : Region W r 0)
    (base : s 214 = (q : ℤ)) (out : s 216 = (r : ℤ)) (cur : Cursor p n 0 s) :
    ∃ a, Traced W emptyText s a (emptyTicks n) (emptyWrites p n) (emptyLog p n) ∧
      Cursor p 0 n a ∧ RowAt a p (0 : Coeff n) ∧ a 28 = (q : ℤ) ∧ a 31 = (r : ℤ) ∧
      a 33 = 0 ∧ a 220 = 0 ∧ a ctl = 1 := by
  obtain ⟨a, init, ptr, destPtr, idx, val⟩ := empty_init rq rr base out cur.one
  have ready : Cursor p n 0 a :=
    ⟨(init.frame _ (by decide)).trans cur.one, (init.frame _ (by decide)).trans cur.count,
      (init.frame _ (by decide)).trans cur.index, (init.frame _ (by decide)).trans cur.dest⟩
  have fit : Fits (W.env 0).width (0 : Coeff n) := fun _ => Nat.zero_le _
  obtain ⟨b, loop, done, zeros, last⟩ := writer_exact dest.high dest.finish fit
    (zero_exact dest) (fun _ => rfl) ready
  have high := dest.high
  refine ⟨b, (init.enlarge Finset.subset_union_left).seq (loop.enlarge Finset.subset_union_right),
    done, zeros, (loop.frame 28 ?_).trans ptr, (loop.frame 31 ?_).trans destPtr,
    (loop.frame 33 ?_).trans idx, (loop.frame 220 ?_).trans val, last⟩ <;>
    rw [mem_loopWrites] <;> omega

#print axioms empty_exact
#print axioms empty_order
#print axioms empty_no_reads

end CVPRelease.SparsePairs
