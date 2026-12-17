import ExactCVP.ReleaseRecoverRowsPlaced

/-! # The indirect accesses during setup

Each entry describes the actual instruction fetched at that prefix.
A blank entry rules out any indirect operation at the given tick.
-/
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
open Edge (Log Observed loopLog)
open Chunks (Access indirect blockLog)

def headerLog (L : Bases) (n : ℕ) : Log :=
  [none,some (.read 258 n),none,some (.read 259 L.x),none,some (.read 260 L.mid),
   none,some (.read 261 L.diff),none,some (.read 262 L.other),none,some (.read 263 L.shift),
   none,some (.read 264 L.dst),none,none]

def pairLog (B : ℕ) (i : Fin a) (f : Fin a → Fin q × Fin q) : Log :=
  [none,none,some (.read (B + i.val*2) (f i).1.val),none,
    some (.read (B + i.val*2 + 1) (f i).2.val)]

def setupLog (L : Bases) (D : Arrays n a b q) (p : TripleIndex a b c) : Log :=
  headerLog L n ++ ((pairLog L.mid p.1 D.mid ++ pairLog L.diff p.2.1 D.diff) ++
    List.replicate 10 none)

theorem header_access (hd : Header L n m) :
    Observed (.seq (block headOps) (block tailOps)) m (headerLog L n) := by
  let rest : Log := [none,some (.read 262 L.other),none,some (.read 263 L.shift),
    none,some (.read 264 L.dst),none,none]
  have front : blockLog headOps m ++ rest = headerLog L n := by
    simp [headOps,blockLog,Named.Op.lower,instr,evalOp,indirect,Finsupp.update_apply,
      hd.dim,hd.x,hd.mid,hd.diff,headerLog,rest]
  rw [← front]
  apply Incumbent.observe_head _ (by simp [headOps,Named.Op.lower])
  apply Observed.ops _ (by simp [tailOps,Named.Op.lower])
  simp [tailOps,headOps,evalBlock,blockLog,Named.Op.lower,instr,evalOp,indirect,
    Finsupp.update_apply,hd.other,hd.shift,hd.dst,rest]

theorem pair_access {B : ℕ} {f : Fin a → Fin q × Fin q}
    (base index left right : Fin 256) (hb : base.val < 29) (hl : 29 < left.val)
    (high : 265 ≤ B) (i : Fin a)
    (ptr : m base.val = (B : ℤ)) (sel : m index.val = (i.val : ℤ))
    (one : m 27 = 1) (data : IDs m B f) :
    Observed (block (pairOps base index left right)) m (pairLog B i f) := by
  have b29 : base.val ≠ 29 := by omega
  have l29 : 29 ≠ left.val := by omega
  have l27 : 27 ≠ left.val := by omega
  have id0 : ((B : ℤ) + (i.val + (i.val : ℤ))).toNat = B + i.val*2 := by omega
  have id1 : ((B : ℤ) + (i.val + (i.val : ℤ)) + 1).toNat = B + i.val*2 + 1 := by omega
  have n0 : B + i.val*2 ≠ 29 := by omega
  have n1 : B + i.val*2 + 1 ≠ 29 := by omega
  have n2 : B + i.val*2 + 1 ≠ left.val := by omega
  apply Observed.ops _ (by simp [pairOps,Named.Op.lower])
  simp [pairOps,blockLog,Named.Op.lower,instr,evalOp,indirect,Finsupp.update_apply,
    b29,l29,l27,ptr,sel,one,id0,id1,n0,n1,n2,(data i).1,(data i).2,pairLog]

theorem ids_access (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (r : Resident L D R h m) (sel : Incumbent.TripleAt p m) (reg : Registers L n m) :
    Observed (.seq (block midOps) (block diffOps)) m
      (pairLog L.mid p.1 D.mid ++ pairLog L.diff p.2.1 D.diff) := by
  obtain ⟨s,first,_⟩ := pair_exact r[22] r[142] r[30] r[31] (by decide) (by decide)
    (by decide) l.mid.toRegion p.1 rm.top rm.ids reg.mid sel.x reg.one r.mid
  have keep : SameOutside (rg 29 5) m s := first.frame.mono (by decide)
  have dif := r.diff.keep (u := s) (fun j hj => keep j (by
    have := l.diff.high
    rw [mem_rg] at hj ⊢
    omega))
  exact (pair_access r[22] r[142] r[30] r[31] (by decide) (by decide) l.mid.high p.1
    reg.mid sel.x reg.one r.mid).seq first rfl
    (pair_access r[23] r[143] r[32] r[33] (by decide) (by decide) l.diff.high p.2.1
      ((keep 23 (by decide)).trans reg.diff) ((keep 143 (by decide)).trans sel.y)
      ((keep 27 (by decide)).trans reg.one) dif)

theorem setup_access (x : Ready L pad w D R h m) (sel : Incumbent.TripleAt p m) :
    Observed setup m (setupLog L D p) := by
  have rm := room pad q c w
  obtain ⟨s,head,reg⟩ := header_exact x.layout rm.top x.data.header
  have fr := (head.enlarge (F := scratch) (by decide)).frame.mono
    (b := writes L n) Finset.subset_union_left
  have data := x.data.keep x.layout fr
  have idx := select_keep x.layout fr sel
  obtain ⟨v,look,_⟩ := ids_exact x.layout rm data idx reg
  exact (header_access x.data.header).seq head rfl
    ((ids_access x.layout rm data idx reg).seq look rfl
      (Observed.ops _ (by simp [scaleOps,Named.Op.lower]) rfl))

#print axioms setup_access
end CVPRelease.RecoverRows
