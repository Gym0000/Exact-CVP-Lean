import ExactCVP.ReleaseRecoverRowsHeader

/-! # Independent two-word ID lookups -/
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

theorem pair_exact {f : Fin a → Fin q × Fin q} {B : ℕ}
    (base index left right : Fin 256) (hb : base.val < 29) (hl : 29 < left.val)
    (hr : left.val < right.val) (loc : Region pad B (a*2)) (i : Fin a)
    (top : pad ≤ W.hi) (width : q ≤ W.hi)
    (ptr : m base.val = (B : ℤ)) (sel : m index.val = (i.val : ℤ))
    (one : m 27 = 1) (data : IDs m B f) :
    ∃ u, ExactRun W (block (pairOps base index left right)) m u 5 {29,left.val,right.val} ∧
      u left.val = ((f i).1.val : ℤ) ∧ u right.val = ((f i).2.val : ℤ) := by
  have hi := loc.high
  have upper := loc.bound
  have b29 : base.val ≠ 29 := by omega
  have l29 : left.val ≠ 29 := by omega
  have l27 : 27 ≠ left.val := by omega
  have lr : left.val ≠ right.val := by omega
  have id0 : ((B : ℤ) + (i.val + (i.val : ℤ))).toNat = B + i.val*2 := by omega
  have id1 : ((B : ℤ) + (i.val + (i.val : ℤ)) + 1).toNat = B + i.val*2 + 1 := by omega
  have n0 : B + i.val*2 ≠ 29 := by omega
  have n1 : B + i.val*2 + 1 ≠ 29 := by omega
  have n2 : B + i.val*2 + 1 ≠ left.val := by omega
  have bi := addr (W := W) (i := i.val) (by omega)
  have bp := addr (W := W) (i := B) (by omega)
  have bl := addr (W := W) ((f i).1.isLt.le.trans width)
  have br := addr (W := W) ((f i).2.isLt.le.trans width)
  have bd : wordBits ((i.val : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have bf : wordBits ((B : ℤ) + (i.val + (i.val : ℤ))) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have bs : wordBits ((B : ℤ) + (i.val + (i.val : ℤ)) + 1) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Int.natCast_succ]
    exact address_word (by omega)
  have b1 : wordBits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W (pairOps base index left right) m := by
    simp [pairOps,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,memoryAddresses,
      Finsupp.update_apply,b29,Ne.symm l29,l27,ptr,sel,one,id0,id1,n0,n1,n2,(data i).1,(data i).2,
      bi,bp,bl,br,bd,bf,bs,b1]
    omega
  have wr : writesIn {29,left.val,right.val} (pairOps base index left right) m := by
    simp [pairOps,writesIn,Named.Op.lower,writeAddr]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_,?_⟩ <;>
    simp [pairOps,evalBlock,Named.Op.lower,evalOp,Finsupp.update_apply,b29,l29,Ne.symm l29,l27,lr,
      ptr,sel,one,id0,id1,n0,n1,n2,(data i).1,(data i).2]

structure Loaded (D : Arrays n a b q) (p : TripleIndex a b c) (m : Mem) : Prop where
  ml : m 30 = ((D.mid p.1).1.val : ℤ)
  mr : m 31 = ((D.mid p.1).2.val : ℤ)
  dl : m 32 = ((D.diff p.2.1).1.val : ℤ)
  dr : m 33 = ((D.diff p.2.1).2.val : ℤ)
  k : m 144 = (p.2.2.val : ℤ)

theorem ids_exact (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (r : Resident L D R h m) (sel : Incumbent.TripleAt p m) (reg : Registers L n m) :
    ∃ u, ExactRun W (.seq (block midOps) (block diffOps)) m u 10 (rg 29 5) ∧ Loaded D p u := by
  obtain ⟨s,first,ml,mr⟩ := pair_exact r[22] r[142] r[30] r[31] (by decide) (by decide)
    (by decide) l.mid.toRegion p.1 rm.top rm.ids reg.mid sel.x reg.one r.mid
  have keep : SameOutside (rg 29 5) m s := first.frame.mono (by decide)
  have dif := r.diff.keep (u := s) (fun j hj => keep j (by
    have := l.diff.high
    rw [mem_rg] at hj ⊢
    omega))
  obtain ⟨u,last,dl,dr⟩ := pair_exact r[23] r[143] r[32] r[33] (by decide) (by decide)
    (by decide) l.diff.toRegion p.2.1 rm.top rm.ids ((keep 23 (by decide)).trans reg.diff)
    ((keep 143 (by decide)).trans sel.y) ((keep 27 (by decide)).trans reg.one) dif
  have path := (first.enlarge (F := rg 29 5) (by decide)).seq (last.enlarge (by decide))
  exact ⟨_,path,(last.frame 30 (by decide)).trans ml,(last.frame 31 (by decide)).trans mr,
    dl,dr,(path.frame 144 (by decide)).trans sel.z⟩

#print axioms pair_exact
#print axioms ids_exact

end CVPRelease.RecoverRows
