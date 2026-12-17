import ExactCVP.ReleaseRecoverRowsIDs

/-! # Row addresses computed at run time with the original stride -/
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

structure Pointers (L : Bases) (D : Arrays n a b q) (p : TripleIndex a b c) (m : Mem) : Prop where
  ml : m 30 = ((L.x + (D.mid p.1).1.val*n : ℕ) : ℤ)
  mr : m 31 = ((L.x + (D.mid p.1).2.val*n : ℕ) : ℤ)
  dl : m 32 = ((L.x + (D.diff p.2.1).1.val*n : ℕ) : ℤ)
  dr : m 33 = ((L.x + (D.diff p.2.1).2.val*n : ℕ) : ℤ)
  other : m 34 = ((L.other + p.2.2.val*n : ℕ) : ℤ)
  shift : m 25 = (L.shift : ℤ)
  dst : m 26 = (L.dst : ℤ)
  one : m 27 = 1
  two : m 28 = 2

theorem scale_exact (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (reg : Registers L n m) (ids : Loaded D p m) :
    ∃ u, ExactRun W (block scaleOps) m u 10 (rg 30 5) ∧
      Pointers L D p u ∧ u 20 = (n : ℤ) := by
  have top := l.high.trans rm.top
  have wn := addr (W := W) (l.dim.trans rm.top)
  have wx := addr (W := W) (l.x.start.trans rm.top)
  have wo := addr (W := W) (l.other.start.trans rm.top)
  have bi (i : Fin q) := addr (W := W) (i.isLt.le.trans rm.ids)
  have bk := addr (W := W) (p.2.2.isLt.le.trans rm.index)
  have bm (i : Fin q) := (Incumbent.row_offset (W := W) i (l.x.bound.trans rm.top)).2
  have bc := (Incumbent.row_offset (W := W) p.2.2 (l.other.bound.trans rm.top)).2
  have safe : safeBlock W scaleOps m := by
    simp [scaleOps,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,memoryAddresses,
      Finsupp.update_apply,reg.dim,reg.x,reg.other,ids.ml,ids.mr,ids.dl,ids.dr,ids.k,
      wn,wx,wo,bi,bk,bm,bc]
    omega
  have wr : writesIn (rg 30 5) scaleOps m := by
    simp [scaleOps,writesIn,Named.Op.lower,writeAddr,mem_rg]
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_,path,⟨?_,?_,?_,?_,?_,(path.frame 25 (by decide)).trans reg.shift,
    (path.frame 26 (by decide)).trans reg.dst,(path.frame 27 (by decide)).trans reg.one,
    (path.frame 28 (by decide)).trans reg.two⟩,(path.frame 20 (by decide)).trans reg.dim⟩ <;>
    simp [scaleOps,evalBlock,Named.Op.lower,evalOp,Finsupp.update_apply,
      reg.dim,reg.x,reg.other,ids.ml,ids.mr,ids.dl,ids.dr,ids.k]

theorem Registers.keep (reg : Registers L n m) (fr : SameOutside (rg 29 5) m u) :
    Registers L n u :=
  ⟨(fr 20 (by decide)).trans reg.dim, (fr 21 (by decide)).trans reg.x,
    (fr 22 (by decide)).trans reg.mid, (fr 23 (by decide)).trans reg.diff,
    (fr 24 (by decide)).trans reg.other, (fr 25 (by decide)).trans reg.shift,
    (fr 26 (by decide)).trans reg.dst, (fr 27 (by decide)).trans reg.one,
    (fr 28 (by decide)).trans reg.two⟩

theorem setup_exact (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (r : Resident L D R h m) (sel : Incumbent.TripleAt p m) :
    ∃ u, ExactRun W setup m u 36 scratch ∧ Pointers L D p u ∧ u 20 = (n : ℤ) := by
  obtain ⟨s,head,reg⟩ := header_exact l rm.top r.header
  have init := head.enlarge (F := scratch) (by decide)
  have fr := init.frame.mono (b := writes L n) Finset.subset_union_left
  obtain ⟨v,look,ids⟩ := ids_exact l rm (r.keep l fr) (select_keep l fr sel) reg
  obtain ⟨u,mul,ptr,dim⟩ := scale_exact l rm (reg.keep look.frame) ids
  exact ⟨u,init.seq ((look.enlarge (by decide)).seq (mul.enlarge (by decide))),ptr,dim⟩

#print axioms scale_exact
#print axioms setup_exact

end CVPRelease.RecoverRows
