import ExactCVP.ReleaseRecoverRowsLog

/-! # Tick-indexed access schedule of the placed decoder -/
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

def readLog (L : Bases) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (p : TripleIndex a b c) (i : Fin n) : Log :=
  let x := fun j : Fin q => some (Access.read (L.x + j.val*n + i.val) (D.X j i))
  [none,x (D.mid p.1).1,none,x (D.mid p.1).2,
   none,x (D.diff p.2.1).1,none,x (D.diff p.2.1).2,
   none,some (.read (L.other + p.2.2.val*n + i.val) (R.other p.2.2 i)),
   none,some (.read (L.shift + i.val) (h i))]

def columnLog (L : Bases) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (p : TripleIndex a b c) (i : Fin n) : Log :=
  (none :: readLog L D R h p i) ++
    (List.replicate 7 none ++ [some (.write (L.dst + i.val) (R.decode h p i))])

def accessLog (L : Bases) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (p : TripleIndex a b c) : Log :=
  setupLog L D p ++ loopLog (columnLog L D R h p) n le_rfl

theorem accessLog_length (L : Bases) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (p : TripleIndex a b c) :
    (accessLog L D R h p).length = ticks n := by
  rw [accessLog,List.length_append,Edge.loopLog_length (ticks := 21) (fun _ => rfl)]
  rfl

theorem get_access {B : ℕ} {f : Coeff n} (i : Fin n) (ptr dst : Fin 256) (ph : ptr.val < 40)
    (rm : Room W pad q c w) (loc : Region pad B n)
    (base : m ptr.val = (B : ℤ)) (idx : m 20 = (i.val : ℤ))
    (row : Edge.RowAt m B f) (width : wordBits (f i) ≤ w)
    (fr : SameOutside (rg 40 6) m u) (lo : 40 ≤ dst.val) (hi : dst.val < 46) :
    ∃ s, ExactRun W (block (getOps ptr dst)) u s 2 (rg 40 6) ∧
      Observed (block (getOps ptr dst)) u [none,some (.read (B+i.val) (f i))] := by
  obtain ⟨s,path,_⟩ := get_row i ptr dst ph rm loc base idx row width fr
  have eq : ((B : ℤ) + i.val).toNat = B + i.val := by omega
  have high := loc.high
  have ne : B+i.val ≠ dst.val := by omega
  have bp := (fr _ (by rw [mem_rg]; omega)).trans base
  have bi := (fr 20 (by decide)).trans idx
  have dv := (fr _ (by rw [mem_rg]; omega)).trans (row i)
  refine ⟨s,path.enlarge (by simp [lo,hi]),?_⟩
  apply Observed.ops _ (by simp [getOps,Named.Op.lower])
  simp [getOps,blockLog,Named.Op.lower,instr,evalOp,indirect,Finsupp.update_apply,
    bp,bi,eq,ne,dv]

theorem reads_access (i : Fin n) (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (wd : Width D R h w) (r : Resident L D R h m) (ptr : Pointers L D p m)
    (idx : m 20 = (i.val : ℤ)) : Observed reads m (readLog L D R h p i) := by
  obtain ⟨_,e₁,h₁⟩ := get_access i r[30] r[40] (by decide) rm (l.x.row _) ptr.ml idx
    (r.x _) (wd.x _ i) (SameOutside.refl _ _) (by decide) (by decide)
  obtain ⟨_,e₂,h₂⟩ := get_access i r[31] r[41] (by decide) rm (l.x.row _) ptr.mr idx
    (r.x _) (wd.x _ i) e₁.frame (by decide) (by decide)
  have e₁₂ := e₁.seq e₂
  obtain ⟨_,e₃,h₃⟩ := get_access i r[32] r[42] (by decide) rm (l.x.row _) ptr.dl idx
    (r.x _) (wd.x _ i) e₁₂.frame (by decide) (by decide)
  obtain ⟨_,e₄,h₄⟩ := get_access i r[33] r[43] (by decide) rm (l.x.row _) ptr.dr idx
    (r.x _) (wd.x _ i) (e₁₂.frame.trans e₃.frame) (by decide) (by decide)
  have e₃₄ := e₃.seq e₄
  have f := e₁₂.frame.trans e₃₄.frame
  obtain ⟨_,e₅,h₅⟩ := get_access i r[34] r[44] (by decide) rm (l.other.row _) ptr.other idx
    (r.other _) (wd.other _ i) f (by decide) (by decide)
  obtain ⟨_,_,h₆⟩ := get_access i r[25] r[45] (by decide) rm l.shift.toRegion ptr.shift idx
    r.shift (wd.shift i) (f.trans e₅.frame) (by decide) (by decide)
  exact (h₁.seq e₁ rfl h₂).seq e₁₂ rfl
    ((h₃.seq e₃ rfl h₄).seq e₃₄ rfl (h₅.seq e₅ rfl h₆))

theorem column_access (i : Fin n) (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (wd : Width D R h w) (rep : Represents D R) (s : Scan L D R h p (i.val+1) m) :
    Observed body m (columnLog L D R h p i) := by
  have top := l.high.trans rm.top
  obtain ⟨v,dec,idx⟩ := down_exact i top (l.dim.trans rm.top) s.ptr.one s.count
  have dat := s.data.keep l (dec.frame.mono (by simp [mem_writes]))
  have ptr := s.ptr.keep (u := v) (fun j lo _ => dec.frame j (by simp; omega))
  obtain ⟨y,load,val⟩ := reads_exact i l rm wd dat ptr idx
  have two := (load.frame 28 (by decide)).trans ptr.two
  obtain ⟨_,z,mathRun,ans⟩ := arithmetic_exact top rm.data wd rep val two
  have dest := (mathRun.frame 26 (by decide)).trans ((load.frame 26 (by decide)).trans ptr.dst)
  have count := (mathRun.frame 20 (by decide)).trans ((load.frame 20 (by decide)).trans idx)
  have saving : Observed (block putOps) z
      [none,some (.write (L.dst + i.val) (R.decode h p i))] := by
    have eq : ((L.dst : ℤ) + i.val).toNat = L.dst + i.val := by omega
    apply Observed.ops _ (by simp [putOps,Named.Op.lower])
    simp [putOps,blockLog,Named.Op.lower,instr,evalOp,indirect,Finsupp.update_apply,
      dest,count,ans,eq]
  have sub : Observed (block downOps) m [none] :=
    Observed.ops _ (by simp [downOps,Named.Op.lower]) rfl
  have arith : Observed (block arithmetic) y (List.replicate 6 none) :=
    Observed.ops _ (by simp [arithmetic,Named.Op.lower]) rfl
  have fr := dec.enlarge (F := rg 20 26) (by decide)
  have rd := load.enlarge (F := rg 20 26) (by decide)
  exact (sub.seq dec rfl (reads_access i l rm wd dat ptr idx)).seq
    (fr.seq rd) rfl (arith.seq mathRun rfl saving)

/-- In every caller, each of the eleven setup loads and all six reads and
one store per column occur at their prescribed ticks, with exact payloads. -/
theorem accesses (x : Ready L pad w D R h m) (sel : Incumbent.TripleAt p m) :
    Observed text m (accessLog L D R h p) := by
  have rm := room pad q c w
  obtain ⟨s,init,ptr,dim⟩ := setup_exact x.layout rm x.data sel
  have pre := init.enlarge (F := writes L n) Finset.subset_union_left
  have start : Scan L D R h p n s :=
    ⟨x.data.keep x.layout pre.frame,ptr,dim,fun i hi => by omega⟩
  exact (setup_access x sel).seq init rfl
    (Observed.countdown (reg := r[20]) (I := Scan L D R h p)
      (W := window pad q c w) (E := writes L n) (f := columnLog L D R h p) (ticks := 21) (fun _ => rfl)
      (fun _ _ inv => inv.count) (fun _ _ inv => inv.control x.layout)
      (by
        intro j v hj inv
        obtain ⟨u,path,res⟩ := Scan.column ⟨j,hj⟩ x.layout rm x.width x.represents inv
        exact ⟨u,path.enlarge (slot_sub ⟨j,hj⟩),res⟩)
      (fun i _ inv => column_access i x.layout rm x.width x.represents inv) start)

#print axioms accessLog
#print axioms accessLog_length
#print axioms accesses
end CVPRelease.RecoverRows
