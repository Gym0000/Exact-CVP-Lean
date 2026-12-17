import ExactCVP.ReleaseRecoverRowsCell

/-! # Backwards scan with an exact prefix frame for every column -/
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

variable {k : ℕ}

def localWrites : Finset ℕ := insert 20 (rg 40 7) ∪ {256}
def slot (L : Bases) (k : ℕ) := insert (L.dst+k) localWrites

theorem mem_slot {j : ℕ} : j ∈ slot L k ↔
    j = L.dst + k ∨ (j = 20 ∨ 40 ≤ j ∧ j < 47) ∨ j = 256 := by
  simp only [slot,localWrites,Finset.mem_insert,Finset.mem_union,mem_rg,Finset.mem_singleton]

theorem slot_sub (i : Fin n) : slot L i.val ⊆ writes L n := by
  intro j hj
  rw [mem_slot] at hj
  rw [mem_writes]
  omega

theorem Pointers.keep (ptr : Pointers L D p m)
    (same : ∀ i, 25 ≤ i → i ≤ 34 → u i = m i) : Pointers L D p u :=
  ⟨(same 30 (by decide) (by decide)).trans ptr.ml,
   (same 31 (by decide) (by decide)).trans ptr.mr,
   (same 32 (by decide) (by decide)).trans ptr.dl,
   (same 33 (by decide) (by decide)).trans ptr.dr,
   (same 34 (by decide) le_rfl).trans ptr.other,
   (same 25 le_rfl (by decide)).trans ptr.shift,
   (same 26 (by decide) (by decide)).trans ptr.dst,
   (same 27 (by decide) (by decide)).trans ptr.one,
   (same 28 (by decide) (by decide)).trans ptr.two⟩

/-- The suffix starting at the countdown already agrees with the decoded vector. -/
structure Scan (L : Bases) (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Coeff n)
    (p : TripleIndex a b c) (k : ℕ) (m : Mem) : Prop where
  data : Resident L D R h m
  ptr : Pointers L D p m
  count : m 20 = (k : ℤ)
  done : ∀ i : Fin n, k ≤ i.val → m (L.dst + i.val) = R.decode h p i

theorem Scan.control (s : Scan L D R h p k m) (l : Layout L pad n a b c q) :
    Scan L D R h p k (m.update 256 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) m).update (a := 256) (by decide) 1
  have high := l.dst.high
  have sub : ({256} : Finset ℕ) ⊆ writes L n := by simp [mem_writes]
  refine ⟨s.data.keep l (fr.mono sub),
    s.ptr.keep (fun i _ hi => fr i (by simp; omega)),(fr 20 (by decide)).trans s.count,?_⟩
  exact fun i le => (fr _ (by simp; omega)).trans (s.done i le)

theorem Scan.column (i : Fin n) (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (wd : Width D R h w) (rep : Represents D R) (s : Scan L D R h p (i.val+1) m) :
    ∃ u, ExactRun W body m u 21 (slot L i.val) ∧ Scan L D R h p i.val u := by
  have top := l.high.trans rm.top
  obtain ⟨v,dec,idx⟩ := down_exact i top (l.dim.trans rm.top) s.ptr.one s.count
  have dec' := dec.enlarge (F := slot L i.val) (by intro j hj; simp at hj; rw [mem_slot]; omega)
  have sub := slot_sub (L := L) i
  have dat := s.data.keep l (dec'.frame.mono sub)
  have ptr := s.ptr.keep (u := v) (fun j lo _ => dec.frame j (by simp; omega))
  obtain ⟨y,load,val⟩ := reads_exact i l rm wd dat ptr idx
  have two := (load.frame 28 (by decide)).trans ptr.two
  obtain ⟨bound,z,mathRun,ans⟩ := arithmetic_exact top rm.data wd rep val two
  have dest := (mathRun.frame 26 (by decide)).trans ((load.frame 26 (by decide)).trans ptr.dst)
  have count := (mathRun.frame 20 (by decide)).trans ((load.frame 20 (by decide)).trans idx)
  obtain ⟨u,store,out⟩ := put_exact i l.dst rm.top dest count ans (bound.trans rm.data)
  have load' := load.enlarge (F := slot L i.val) (by
    intro j hj
    rw [mem_rg] at hj
    rw [mem_slot]
    omega)
  have mathRun' := mathRun.enlarge (F := slot L i.val) (by intro j hj; simp at hj; rw [mem_slot]; omega)
  have store' := store.enlarge (F := slot L i.val) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rw [mem_slot]
    omega)
  have path := (dec'.seq load').seq (mathRun'.seq store')
  have high := l.dst.high
  refine ⟨u,path,s.data.keep l (path.frame.mono sub),
    s.ptr.keep (fun j lo hi => path.frame j (by rw [mem_slot]; omega)),
    (store.frame 20 (by simp; omega)).trans count,?_⟩
  intro j le
  rcases le.eq_or_lt with eq | lt
  · exact Fin.ext eq ▸ out
  · exact (path.frame _ (by rw [mem_slot]; omega)).trans (s.done j lt)

theorem exact_run (l : Layout L pad n a b c q) (rm : Room W pad q c w)
    (wd : Width D R h w) (rep : Represents D R) (data : Resident L D R h m)
    (sel : Incumbent.TripleAt p m) :
    ∃ u, ExactRun W text m u (ticks n) (writes L n) ∧
      Edge.RowAt u L.dst (R.decode h p) ∧ u 20 = 0 ∧ u 256 = 1 := by
  obtain ⟨s,init,ptr,dim⟩ := setup_exact l rm data sel
  have pre := init.enlarge (F := writes L n) Finset.subset_union_left
  have start : Scan L D R h p n s := ⟨data.keep l pre.frame,ptr,dim,fun i hi => by omega⟩
  have top := l.high.trans rm.top
  obtain ⟨z,loop,done,ctrl⟩ := ExactRun.countdown (r := r[20]) (b := body)
    (I := Scan L D R h p) (ticks := 21) (E := writes L n) (W := W)
    (by change 256 < W.hi; omega) (by change 256 ∈ writes L n; rw [mem_writes]; omega)
    (l.dim.trans rm.top) (fun _ _ inv => inv.count) (fun _ _ inv => inv.control l) (by
      intro k v hk inv
      obtain ⟨u,path,res⟩ := Scan.column ⟨k,hk⟩ l rm wd rep inv
      exact ⟨u,path.enlarge (slot_sub ⟨k,hk⟩),res⟩) start
  exact ⟨z,pre.seq loop,fun i => done.done i (Nat.zero_le _),by simpa using done.count,ctrl⟩

#print axioms Scan.column
#print axioms exact_run

end CVPRelease.RecoverRows
