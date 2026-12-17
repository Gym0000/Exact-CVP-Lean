import ExactCVP.ReleaseKernelRAMSelect

/-! # Signed reduction and operand bounds for a single matrix entry -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

variable {j : ℕ} {c : ℤ}

def work : Finset ℕ := insert ctl (Finset.Icc 46 53)
def localWrites : Finset ℕ := insert ctl {49,52}
def loopWrites (q n : ℕ) := work ∪ rg q (n*n)

theorem mem_work {a : ℕ} : a ∈ work ↔ a = 256 ∨ 46 ≤ a ∧ a ≤ 53 := by
  simp [work, show ctl = 256 from rfl]

theorem local_sub : localWrites ⊆ work := by
  intro a ha
  simp [localWrites, show ctl = 256 from rfl] at ha
  rw [mem_work]
  omega

theorem loop_sub : loopWrites q n ⊆ writes q n := by
  intro a ha
  rw [loopWrites, Finset.mem_union, mem_work, mem_rg] at ha
  rw [mem_writes]
  omega

theorem Ready.keep (h : Ready p q z j c s) (l : Layout W p q n)
    (fr : SameOutside (loopWrites q n) s u) : Ready p q z j c u := by
  have := l.dstHigh
  refine ⟨h.input.keep l (fr.mono loop_sub), (fr 227 ?_).trans h.idx,
    (fr 34 ?_).trans h.coef, (fr 45 ?_).trans h.one⟩ <;>
    rw [loopWrites, Finset.mem_union, mem_work, mem_rg] <;> omega

theorem Ready.work (h : Ready p q z j c s) (l : Layout W p q n)
    (fr : SameOutside work s u) : Ready p q z j c u :=
  h.keep l (fr.mono Finset.subset_union_left)

theorem matrix_bits [NeZero P] (z : Residues n P) (j : ℕ) (c : ℤ) (i k : Fin n) :
    bits (matrix z j c i k) ≤ P.size := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne P)
  have hp : (0 : ℤ) < P := by omega
  unfold matrix
  split_ifs
  · exact le_rfl
  · apply Nat.size_le_size
    have low := Int.emod_nonneg (-(↑(z k).val : ℤ) * c) hp.ne'
    have high := Int.emod_lt_of_pos (-(↑(z k).val : ℤ) * c) hp
    omega
  · exact Nat.size_le_size pos
  · exact Nat.zero_le _

theorem residue_exact [NeZero P] (k : Fin n) (l : Layout W p q n)
    (h : Input p q z s) (col : s 48 = k.val) (hw : width P.size ≤ W.width) :
    ∃ u, ExactRun W (block residueOps) s u 2 localWrites ∧ u 49 = (z k).val := by
  have lo := l.srcHigh
  have hi := l.srcEnd
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (by omega)
  have wa : bits ((p : ℤ)+k.val) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add] using address_word (w := W) (i := p+k.val) (by omega)
  have sm : addressBits (z k).val ≤ (W.env 0).width :=
    (Nat.size_le_size (ZMod.val_lt (z k)).le).trans (modBits hw)
  have addrEq : ((p : ℤ)+k.val).toNat = p+k.val := by omega
  change bits (↑(z k).val : ℤ) ≤ _ at sm
  simp at sm
  have safe : safeBlock W residueOps s := by
    simp (disch := omega) [residueOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, ite_eq_right, col, h.source, addrEq, h.data k]
    omega
  have wr : writesIn localWrites residueOps s := by
    simp [residueOps, writesIn, Named.Op.lower, writeAddress, localWrites]
  refine ⟨_, ExactRun.ofBlock residueOps safe wr, ?_⟩
  simp (disch := omega) [residueOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    ite_eq_right, col, h.source, addrEq, h.data k]

theorem reduce_exact {a : ℕ} (room : 256 < W.hi) (arg : s 49 = a)
    (coef : s 34 = c) (modulus : s 221 = P) (ha : a ≤ P)
    (hc : bits c ≤ 2*P.size+2) (hw : width P.size ≤ W.width) :
    ∃ u, ExactRun W (block reduceOps) s u 4 localWrites ∧ u 49 = (-(a : ℤ) * c) % P := by
  have inside := enough hw
  have small : bits (-(a : ℤ)) ≤ P.size := by
    change (-(a : ℤ)).natAbs.size ≤ _
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.size_le_size ha
  have wa : addressBits a ≤ (W.env 0).width := (Nat.size_le_size ha).trans (modBits hw)
  have wp := modBits hw
  have prod : bits (-(a : ℤ) * c) ≤ (W.env 0).width :=
    (LinftySVP.Random.bits_mul_le ..).trans (by omega)
  have safe : safeBlock W reduceOps s := by
    simp at prod small
    simp [reduceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, arg, coef, modulus]
    omega
  have wr : writesIn localWrites reduceOps s := by
    simp [reduceOps, writesIn, Named.Op.lower, writeAddress, localWrites]
  refine ⟨_, ExactRun.ofBlock reduceOps safe wr, ?_⟩
  simp [reduceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, arg, coef, modulus]

theorem off_diagonal [NeZero P] (k : Fin n) (l : Layout W p q n) (h : Ready p q z j c s)
    (col : s 48 = k.val) (hc : bits c ≤ 2*P.size+2) (hw : width P.size ≤ W.width) :
    ∃ u, ExactRun W (.seq (block residueOps) (block reduceOps)) s u 6 localWrites ∧
      u 49 = (-(↑(z k).val : ℤ) * c) % P := by
  obtain ⟨v,read,arg⟩ := residue_exact k l h.input col hw
  have keep := h.work l (read.frame.mono local_sub)
  obtain ⟨u,reduce,value⟩ := reduce_exact l.room arg keep.coef keep.input.modulus
    (ZMod.val_lt (z k)).le hc hw
  exact ⟨u,read.seq reduce,value⟩

#print axioms matrix_bits
#print axioms off_diagonal

end CVPRelease.KernelRAM

