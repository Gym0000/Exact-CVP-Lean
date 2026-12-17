import ExactCVP.ReleaseRecoverRowsReads

/-! # Signed Euclidean division and a single paid destination write -/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, Program → Prog, State → Cpu, run → runRAM
open Edge (ExactRun)

variable {a b c n q w pad : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {m u : Mem} {W : Window}
variable {D : Arrays n a b q} {L : Bases}
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp, writeAddress → writeAddr
open LinftySVP.Algorithm renaming addressBits → addrBits

open LinftySVP.Algorithm renaming bits_add_bound → addWidth, bits_sub_bound → subWidth

theorem down_exact (i : Fin n) (top : 265 ≤ W.hi) (dim : n ≤ W.hi)
    (one : m 27 = 1) (count : m 20 = ((i.val+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun W (block downOps) m u 1 {20} ∧ u 20 = (i.val : ℤ) := by
  have wc : wordBits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (i.isLt.trans_le dim)
  have w1 : wordBits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W downOps m := by
    simp [downOps,safeBlock,safeOp,Named.Op.lower,instr,operands,memoryAddresses,
      count,one,wc,w1]
    omega
  have wr : writesIn {20} downOps m := by
    simp [downOps,writesIn,Named.Op.lower,writeAddr]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_⟩
  simp [downOps,evalBlock,Named.Op.lower,evalOp,count,one]

/-- This statement allows arbitrary signs and odd numerators. -/
theorem signed_exact {x y z t v g : ℤ} (top : 265 ≤ W.hi)
    (wide : w+5 ≤ (W.env 0).width)
    (hx : m 40 = x) (hy : m 41 = y) (hz : m 42 = z) (ht : m 43 = t)
    (hv : m 44 = v) (hg : m 45 = g) (two : m 28 = 2)
    (wx : wordBits x ≤ w) (wy : wordBits y ≤ w) (wz : wordBits z ≤ w)
    (wt : wordBits t ≤ w) (wv : wordBits v ≤ w) (wg : wordBits g ≤ w) :
    let result := (x+y+z-t)/2+v+g
    wordBits result ≤ w+5 ∧
    ∃ u, ExactRun W (block arithmetic) m u 6 {40} ∧ u 40 = result := by
  intro result
  have a1 := addWidth _ _ wx wy
  have a2 := addWidth _ _ a1 (wz.trans (by omega))
  have a3 := subWidth _ _ a2 (wt.trans (by omega))
  have div : wordBits ((x+y+z-t)/2) ≤ w+3 :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans a3
  have a4 := addWidth _ _ div (wv.trans (by omega))
  have w2 : wordBits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have safe : safeBlock W arithmetic m := by
    simp [arithmetic,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,memoryAddresses,
      Finsupp.update_apply,hx,hy,hz,ht,hv,hg,two,w2]
    omega
  have wr : writesIn {40} arithmetic m := by
    simp [arithmetic,writesIn,Named.Op.lower,writeAddr]
  refine ⟨addWidth _ _ a4 (wg.trans (by omega)),_,ExactRun.ofBlock _ safe wr,?_⟩
  simp [arithmetic,evalBlock,Named.Op.lower,evalOp,Finsupp.update_apply,hx,hy,hz,ht,hv,hg,
    two,result]

theorem arithmetic_exact {i : Fin n} (top : 265 ≤ W.hi) (wide : w+5 ≤ (W.env 0).width)
    (wd : Width D R h w) (rep : Represents D R)
    (v : Values D R h p i m) (two : m 28 = 2) :
    wordBits (R.decode h p i) ≤ w+5 ∧
    ∃ u, ExactRun W (block arithmetic) m u 6 {40} ∧ u 40 = R.decode h p i := by
  rw [Twice.Tables.decode,← rep.mid,← rep.diff]
  exact signed_exact top wide v.ml v.mr v.dl v.dr v.other v.shift two
    (wd.x _ _) (wd.x _ _) (wd.x _ _) (wd.x _ _) (wd.other _ _) (wd.shift _)

theorem put_exact {B : ℕ} {z : ℤ} (i : Fin n) (loc : Region pad B n) (top : pad ≤ W.hi)
    (ptr : m 26 = (B : ℤ)) (idx : m 20 = (i.val : ℤ)) (v : m 40 = z)
    (width : wordBits z ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block putOps) m u 2 {46,B+i.val} ∧ u (B+i.val) = z := by
  obtain ⟨lo,hi⟩ := loc.cell i
  have bp := addr (W := W) (i := B) (by omega)
  have bi := addr (W := W) (i := i.val) (by omega)
  have ad : wordBits ((B : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (hi.le.trans top)
  have eq : ((B : ℤ) + i.val).toNat = B+i.val := by omega
  have safe : safeBlock W putOps m := by
    simp [putOps,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,memoryAddresses,
      Finsupp.update_apply,ptr,idx,v,width,bp,bi,ad,eq]
    omega
  have wr : writesIn {46,B+i.val} putOps m := by
    simp [putOps,writesIn,Named.Op.lower,writeAddr,evalOp,Finsupp.update_apply,ptr,idx,eq]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_⟩
  simp [putOps,evalBlock,Named.Op.lower,evalOp,Finsupp.update_apply,ptr,idx,v,eq]

#print axioms down_exact
#print axioms signed_exact
#print axioms arithmetic_exact
#print axioms put_exact

end CVPRelease.RecoverRows
