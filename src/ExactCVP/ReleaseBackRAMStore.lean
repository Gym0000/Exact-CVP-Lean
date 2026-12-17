import ExactCVP.ReleaseBackRAMLayout

/-! # Initialization and the common signed store -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed Log)
open ScoreRAM (Traced)
open Chunks (blockLog indirect)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

variable {W : Window} {s y : Mem} {p : Ports} {n k : ℕ}

theorem init_exact (l : Layout W p n) (args : Args p n k s) :
    ∃ y, Traced W (block initOps) s y 5 scratch [none,none,none,none,none] ∧
      Live p n n y ∧ y 22 = 0 := by
  have room := l.room
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word l.bound
  have wo : LinftySVP.Algorithm.addressBits p.out ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.outEnd)
  have one : wordBits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : wordBits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, args.dim, args.dest, wn, wo, one, zero]
    omega
  have wr : writesIn scratch initOps s := by
    simp [initOps, writesIn, Named.Op.lower, writeAddr, mem_scratch]
  refine ⟨_, ⟨ExactRun.ofBlock initOps safe wr, rfl,
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl⟩, ⟨?_,?_,?_,?_⟩, ?_⟩ <;>
    simp [initOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, args.dim, args.dest]

def putLog (p : Ports) (i : Fin n) (a : ℤ) : Log :=
  [none, some (.write (p.out+i.val) a)]

theorem put_sub (p : Ports) (i : Fin n) :
    ({29, p.out+i.val} : Finset ℕ) ⊆ writes p.out n := by
  apply Finset.insert_subset
  · exact scratch_sub (by decide)
  · exact Finset.singleton_subset_iff.mpr
      (Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩))

/-- The destination is unrestricted on entry. The footprint isolates the
one changed cell even when the output vector is also the next dot input. -/
theorem put_exact (i : Fin n) {a : ℤ} (l : Layout W p n) (h : Live p n i.val s)
    (acc : s 22 = a) (wa : wordBits a ≤ (W.env 0).width) :
    ∃ y, Traced W (block putOps) s y 2 {29,p.out+i.val} (putLog p i a) ∧
      Live p n i.val y ∧ y (p.out+i.val) = a ∧ y 22 = a := by
  obtain ⟨lo, hi⟩ := ((l.row i).addresses i).2
  have wo : LinftySVP.Algorithm.addressBits p.out ≤ (W.env 0).width := address_word (i := p.out) (by omega)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have addr : wordBits ((p.out : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((p.out : ℤ) + i.val).toNat = p.out + i.val := by omega
  have safe : safeBlock W putOps s := by
    simp [putOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, h.ptr, h.count, acc, wa, wo, wi, addr, eff]
    omega
  have wr : writesIn {29,p.out+i.val} putOps s := by
    simp [putOps, writesIn, Named.Op.lower, writeAddr, opEval,
      Finsupp.update_apply, h.ptr, h.count, eff]
  have obs : Observed (block putOps) s (putLog p i a) := by
    apply Observed.ops _ (by simp [putOps, Named.Op.lower])
    simp [putOps, putLog, blockLog, Named.Op.lower, instr, opEval, indirect,
      Finsupp.update_apply, h.ptr, h.count, eff, acc]
  have path := ExactRun.ofBlock putOps safe wr
  have kept (r : ℕ) (hr : r < 29 ∨ r = 202) : evalBlock putOps s r = s r := by
    apply path.frame
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨_, ⟨path, rfl, obs⟩, ⟨(kept _ (by decide)).trans h.one,
    (kept _ (by decide)).trans h.count, (kept _ (by decide)).trans h.ptr,
    (kept _ (by decide)).trans h.dim⟩, ?_, (kept _ (by decide)).trans acc⟩
  simp [putOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, h.ptr, h.count, acc, eff]

theorem put_other (l : Layout W p n) {i j : Fin n}
    (fr : SameOutside {29,p.out+i.val} s y) (ne : j ≠ i) :
    y (p.out+j.val) = s (p.out+j.val) := by
  have := l.outHigh
  have : j.val ≠ i.val := mt Fin.ext ne
  apply fr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

#print axioms init_exact
#print axioms put_exact

end CVPRelease.BackRAM
