import ExactCVP.ReleaseRouteKeysRAMSetup

/-! # The two physical calls inside a visit -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

variable {a : Table} {W : Window} {s v : Mem} {i : Fin a.u} {r p : ℕ}

/-- The transient value in the very cell that will receive the merged key. -/
def PackedWord (a : Table) (i : Fin a.u) (s : Mem) : Prop :=
  s (a.keys+i.val) = (PackRows.key a.w (a.vector i) : ℤ)

def VectorAt (a : Table) (i : Fin a.u) (s : Mem) : Prop :=
  ∀ k : Fin a.n, s (a.tmp+k.val) = a.vector i k

theorem Layout.dimWord (l : Layout a W) :
    mag (15*(a.d : ℤ)+a.m) ≤ (W.env 0).width := by
  simpa [Table.n] using address_word l.dim

theorem Layout.unitWord (l : Layout a W) : mag 1 ≤ (W.env 0).width :=
  address_word (i := 1) (by have := l.room; omega)

theorem Layout.index (l : Layout a W) (i : Fin a.u) :
    addrBits i.val ≤ (W.env 0).width := addressWidth (i.isLt.le.trans l.count)

private def headerWrites := insert 60 (rg 210 6)

private theorem openKey_exact (l : Layout a W) (h : Live a (i.val+1) p s) :
    Exact W (block openKey) s 8 (touch a i) (fun v =>
      Live a i.val p v ∧ KeyRow.Stored (a.request i) v) := by
  have room := l.room
  have top := l.dim
  unfold Table.n at top
  have wd := addressWidth (W := W) (p := a.d) (by omega)
  have wm := addressWidth (W := W) (p := a.m) (by omega)
  have wx := addressWidth (W := W) (p := a.src) (by have := l.srcEnd; omega)
  have wa := addressWidth (W := W) (p := a.mat) (by have := l.matEnd; omega)
  have wt := addressWidth (W := W) (p := a.tmp) (by have := l.tmpEnd; omega)
  have wc := address_word (w := W) (i := i.val+1) (i.isLt.trans_le l.count)
  rw [Int.natCast_succ] at wc
  have wo : mag ((i.val : ℤ)*(15*(a.d : ℤ)+a.m)) ≤ (W.env 0).width := by
    have row := l.rowEnd i
    unfold Table.row at row
    simpa [Table.n] using address_word (w := W) (i := i.val*a.n) (by omega)
  have run : Exact W (block openKey) s 8 headerWrites (fun v =>
      v 60 = (i.val : ℤ) ∧ v 210 = (a.d : ℤ) ∧ v 211 = (a.m : ℤ) ∧ v 212 = (a.j : ℤ) ∧
      v 213 = (a.row i : ℤ) ∧ v 214 = (a.mat : ℤ) ∧ v 215 = (a.tmp : ℤ)) := by
    apply Exact.block
    · simp [openKey,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
        Finsupp.update_apply,h.input.dim,h.input.cols,h.input.level,h.input.src,h.input.mat,
        h.input.tmp,h.one,h.count,h.dim,l.dimWord,l.index i,l.unitWord,l.level,wd,wm,wx,wa,wt,wc,wo]
      omega
    · simp [openKey,writesIn,Named.Op.lower,writeAddress,headerWrites]
    · simp [openKey,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.input.dim,h.input.cols,
        h.input.level,h.input.src,h.input.mat,h.input.tmp,h.one,h.count,h.dim,Table.row]
  have sub : headerWrites ⊆ touch a i := by
    intro q hq
    rw [headerWrites,Finset.mem_insert,mem_rg] at hq
    rw [touch,Finset.mem_insert,Finset.mem_insert,mem_cell,mem_low]
    omega
  apply run.mono sub
  rintro v f ⟨count,d,m,j,src,mat,tmp⟩
  have cfg := h.toConfig.keep l (f.mono sub)
  exact ⟨⟨cfg,count,(f 66 (by decide)).trans h.peak⟩,
    d,m,j,src,mat,tmp,cfg.input.coeff i,cfg.input.entry⟩

theorem residues_exact (l : Layout a W) (h : Live a (i.val+1) p s) :
    Exact W residues s (8+Clock.keyTicks a.d a.m a.j) (touch a i)
      (fun v => Live a i.val p v ∧ VectorAt a i v) := by
  refine (openKey_exact l h).seq Finset.Subset.rfl ?_
  rintro v _ ⟨cur,args⟩
  apply (Clock.key_exact (l.keyLayout i) args).mono (key_sub.trans cell_touch)
  exact fun _ f out => ⟨cur.keep l (f.mono key_sub),out.vector⟩

private theorem openPack_exact (l : Layout a W) (h : Live a i.val p s) (vec : VectorAt a i s) :
    Exact W (block openPack) s 5 (cell a i) (fun v =>
      Live a i.val p v ∧ PackRows.Input a.tmp (a.keys+i.val) a.w (u := 1)
        (fun _ => a.vector i) v) := by
  have room := l.room
  have wt := addressWidth (W := W) (p := a.tmp) (by have := l.tmpEnd; omega)
  have wk := addressWidth (W := W) (p := a.keys) (by have := l.keysEnd; omega)
  have ww := smallWidth (Nat.le_of_succ_le l.word)
  have run : Exact W (block openPack) s 5 (rg 210 5)
      (fun v => PackRows.Args v a.tmp (a.keys+i.val) 1 a.n a.w) := by
    apply Exact.block
    · simp [openPack,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
        Finsupp.update_apply,h.input.tmp,h.input.keys,h.count,h.one,h.dim,h.width,
        l.unitWord,l.dimWord,l.index i,ww,wt,wk]
      omega
    · simp [openPack,writesIn,Named.Op.lower,writeAddress]
    · constructor <;> simp [openPack,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
        h.input.tmp,h.input.keys,h.count,h.one,h.dim,h.width]
  have sub : rg 210 5 ⊆ cell a i := by
    intro q hq
    apply low_cell
    rw [mem_rg] at hq
    rw [mem_low]
    omega
  apply run.mono sub
  intro v f args
  refine ⟨h.keep l (f.mono sub),args,?_⟩
  intro t k
  have zero : t.val = 0 := by omega
  simp only [zero,zero_mul,add_zero]
  exact (f _ (by rw [mem_rg]; have := l.tmpHigh; omega)).trans (vec k)

/-- The one-row packer needs no extra high word for its output. -/
theorem pack_exact (l : Layout a W) (h : Live a i.val p s) (vec : VectorAt a i s) :
    Exact W pack s (5+PackRows.packTicks 1 a.n a.w) (cell a i)
      (fun v => Live a i.val p v ∧ PackedWord a i v) := by
  refine (openPack_exact l h vec).seq Finset.Subset.rfl ?_
  rintro v _ ⟨cur,args⟩
  obtain ⟨t,run,out⟩ := PackRows.pack_exact (l.packLayout i) args (fun _ => a.fits i) l.packed
  have path := run.enlarge (pack_sub (i := i))
  exact ⟨t,path.steps,⟨cur.keep l path.frame,out.keysAt 0⟩,path.frame,path.writes⟩

end CVPRelease.RouteKeysRAM
