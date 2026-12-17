import ExactCVP.ReleaseRecoverRowsSetup

/-! # Six signed reads at the next column

The intermediate frames refer to the memory at the start of the column.
Only registers 40 through 45 change during the loads.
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

variable {k B : ℕ} {v : ℤ}

theorem get_exact (ptr dst : Fin 256) (ph : ptr.val < 40)
    (high : 265 ≤ B) (upper : B + k < W.hi)
    (base : m ptr.val = (B : ℤ)) (idx : m 20 = (k : ℤ))
    (data : m (B+k) = v) (width : wordBits v ≤ (W.env 0).width)
    (fr : SameOutside (rg 40 6) m u) :
    ∃ s, ExactRun W (block (getOps ptr dst)) u s 2 {dst.val} ∧ s dst.val = v := by
  have eq : ((B : ℤ) + k).toNat = B + k := by omega
  have ne : B+k ≠ dst.val := by omega
  have bp := (fr _ (by rw [mem_rg]; omega)).trans base
  have bi := (fr 20 (by decide)).trans idx
  have dv := (fr _ (by rw [mem_rg]; omega)).trans data
  have wp := addr (W := W) (i := B) (by omega)
  have wi := addr (W := W) (i := k) (by omega)
  have ws : wordBits ((B : ℤ) + k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word upper.le
  have safe : safeBlock W (getOps ptr dst) u := by
    simp [getOps,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,memoryAddresses,
      Finsupp.update_apply,bp,bi,eq,ne,dv,width,wp,wi,ws]
    omega
  have wr : writesIn {dst.val} (getOps ptr dst) u := by
    simp [getOps,writesIn,Named.Op.lower,writeAddr]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_⟩
  simp [getOps,evalBlock,Named.Op.lower,evalOp,Finsupp.update_apply,bp,bi,eq,ne,dv]

theorem get_row {f : Coeff n} (i : Fin n) (ptr dst : Fin 256) (ph : ptr.val < 40)
    (rm : Room W pad q c w) (loc : Region pad B n)
    (base : m ptr.val = (B : ℤ)) (idx : m 20 = (i.val : ℤ))
    (row : Edge.RowAt m B f) (width : wordBits (f i) ≤ w)
    (fr : SameOutside (rg 40 6) m u) :
    ∃ s, ExactRun W (block (getOps ptr dst)) u s 2 {dst.val} ∧ s dst.val = f i :=
  get_exact ptr dst ph loc.high ((loc.cell i).2.trans_le rm.top) base idx (row i)
    (width.trans ((Nat.le_add_right ..).trans rm.data)) fr

structure Values (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Coeff n)
    (p : TripleIndex a b c) (i : Fin n) (m : Mem) : Prop where
  ml : m 40 = D.X (D.mid p.1).1 i
  mr : m 41 = D.X (D.mid p.1).2 i
  dl : m 42 = D.X (D.diff p.2.1).1 i
  dr : m 43 = D.X (D.diff p.2.1).2 i
  other : m 44 = R.other p.2.2 i
  shift : m 45 = h i

theorem reads_exact (i : Fin n) (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (wd : Width D R h w) (r : Resident L D R h m) (ptr : Pointers L D p m)
    (idx : m 20 = (i.val : ℤ)) :
    ∃ u, ExactRun W reads m u 12 (rg 40 6) ∧ Values D R h p i u := by
  obtain ⟨s₁,e₁,h₁⟩ := get_row i r[30] r[40] (by decide) rm (l.x.row _) ptr.ml idx
    (r.x _) (wd.x _ i) (SameOutside.refl _ _)
  have t₁ := e₁.enlarge (F := rg 40 6) (by decide)
  obtain ⟨s₂,e₂,h₂⟩ := get_row i r[31] r[41] (by decide) rm (l.x.row _) ptr.mr idx
    (r.x _) (wd.x _ i) t₁.frame
  have t₂ := e₂.enlarge (F := rg 40 6) (by decide)
  have f₂ := t₁.frame.trans t₂.frame
  obtain ⟨s₃,e₃,h₃⟩ := get_row i r[32] r[42] (by decide) rm (l.x.row _) ptr.dl idx
    (r.x _) (wd.x _ i) f₂
  have t₃ := e₃.enlarge (F := rg 40 6) (by decide)
  have f₃ := f₂.trans t₃.frame
  obtain ⟨s₄,e₄,h₄⟩ := get_row i r[33] r[43] (by decide) rm (l.x.row _) ptr.dr idx
    (r.x _) (wd.x _ i) f₃
  have t₄ := e₄.enlarge (F := rg 40 6) (by decide)
  have f₄ := f₃.trans t₄.frame
  obtain ⟨s₅,e₅,h₅⟩ := get_row i r[34] r[44] (by decide) rm (l.other.row _) ptr.other idx
    (r.other _) (wd.other _ i) f₄
  have t₅ := e₅.enlarge (F := rg 40 6) (by decide)
  have f₅ := f₄.trans t₅.frame
  obtain ⟨s₆,e₆,h₆⟩ := get_row i r[25] r[45] (by decide) rm l.shift.toRegion ptr.shift idx
    r.shift (wd.shift i) f₅
  have t₆ := e₆.enlarge (F := rg 40 6) (by decide)
  refine ⟨_,(t₁.seq t₂).seq ((t₃.seq t₄).seq (t₅.seq t₆)),?_,?_,?_,?_,?_,h₆⟩
  · rw [e₆.frame 40 (by decide), e₅.frame 40 (by decide), e₄.frame 40 (by decide),
      e₃.frame 40 (by decide), e₂.frame 40 (by decide), h₁]
  · rw [e₆.frame 41 (by decide), e₅.frame 41 (by decide), e₄.frame 41 (by decide),
      e₃.frame 41 (by decide), h₂]
  · rw [e₆.frame 42 (by decide), e₅.frame 42 (by decide), e₄.frame 42 (by decide), h₃]
  · rw [e₆.frame 43 (by decide), e₅.frame 43 (by decide), h₄]
  · rw [e₆.frame 44 (by decide), h₅]

#print axioms reads_exact

end CVPRelease.RecoverRows
