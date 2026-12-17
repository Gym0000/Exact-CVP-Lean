import ExactCVP.ReleaseKernelRAMEntry

/-! # Row-major materialization in arbitrary destination memory -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

variable {j r : ℕ} {c : ℤ}

theorem init_exact (l : Layout W p q n) (rank : s 210 = n) :
    ∃ u, ExactRun W (block flatInit) s u 1 work ∧ u 46 = (n*n : ℕ) := by
  have room := l.room
  have wn : addressBits n ≤ (W.env 0).width := address_word l.rank
  have safe : safeBlock W flatInit s := by
    simp [flatInit, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, rank]
    omega
  have wr : writesIn work flatInit s := by
    simp [flatInit, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_, ExactRun.ofBlock flatInit safe wr, ?_⟩
  simp [flatInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rank]

theorem unpack_exact (b : Fin (n*n)) (l : Layout W p q n) (rank : s 210 = n)
    (one : s 45 = 1) (cnt : s 46 = (b.val+1 : ℕ)) :
    ∃ u, ExactRun W (block unpack) s u 3 work ∧
      u 46 = b.val ∧ u 47 = b.divNat.val ∧ u 48 = b.modNat.val := by
  have room := l.room
  have wn : addressBits n ≤ (W.env 0).width := address_word l.rank
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wb : addressBits b.val ≤ (W.env 0).width := address_word (b.isLt.le.trans l.square)
  have ws : bits ((b.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (b.isLt.trans_le l.square)
  have safe : safeBlock W unpack s := by
    simp [unpack, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, one, cnt]
    omega
  have wr : writesIn work unpack s := by
    simp [unpack, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_, ExactRun.ofBlock unpack safe wr, ?_⟩
  simp [unpack, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, one, cnt, rank]

theorem put_exact {x : ℤ} (b : Fin (n*n)) (l : Layout W p q n) (dest : s 226 = q)
    (cnt : s 46 = b.val) (out : s 49 = x) (wide : bits x ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block putOps) s u 2 {53,q+b.val} ∧ u (q+b.val) = x := by
  have lo := l.dstHigh
  have hi := l.dstEnd
  have wq : addressBits q ≤ (W.env 0).width := address_word (by omega)
  have wb : addressBits b.val ≤ (W.env 0).width := address_word (by omega)
  have wa : bits ((q : ℤ)+b.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((q : ℤ)+b.val).toNat = q+b.val := by omega
  have safe : safeBlock W putOps s := by
    simp [putOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, dest, cnt, out, eff]
    omega
  have wr : writesIn {53,q+b.val} putOps s := by
    simp [putOps, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, dest, cnt, eff]
  refine ⟨_, ExactRun.ofBlock putOps safe wr, ?_⟩
  simp [putOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, dest, cnt, out, eff]

/-- Every flat index at or above the counter contains the final word. -/
structure Filling (p q : ℕ) (z : Residues n P) (j : ℕ) (c : ℤ) (r : ℕ) (s : Memory) : Prop where
  live : Ready p q z j c s
  count : s 46 = r
  done : ∀ b : Fin (n*n), r ≤ b.val → s (q+b.val) = matrix z j c b.divNat b.modNat

theorem Filling.stable (h : Filling p q z j c r s) (l : Layout W p q n) :
    Filling p q z j c r (s.update ctl 1) := by
  have keep := (SameOutside.refl work s).update (show ctl ∈ work by simp [work]) 1
  refine ⟨h.live.work l keep, ?_, ?_⟩
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, h.count]
  · have := l.dstHigh
    exact fun b hb => (keep _ (by rw [mem_work]; omega)).trans (h.done b hb)

theorem cell_run [NeZero P] (b : Fin (n*n)) (l : Layout W p q n)
    (h : Filling p q z j c (b.val+1) s) (hj : j ≤ n) (hc : bits c ≤ 2*P.size+2)
    (hw : width P.size ≤ W.width) :
    Runs W cell s 21 (loopWrites q n) (Filling p q z j c b.val) := by
  obtain ⟨a,step,cnt,row,col⟩ := unpack_exact b l h.live.input.rank h.live.one h.count
  have ha := h.live.work l step.frame
  obtain ⟨v,test,t⟩ := compare_exact _ _ l row col ha.idx hj
  have test' := test.enlarge (F := work) (by
    intro i hi
    simp at hi
    rw [mem_work]
    omega)
  have hv := ha.work l test'.frame
  obtain ⟨w,k,computed,rate,value⟩ := entry_exact _ _ l hv t
    ((test.frame 48 (by decide)).trans col) hc hw
  have live := hv.work l (computed.frame.mono local_sub)
  have count := (computed.frame 46 (by decide)).trans ((test.frame 46 (by decide)).trans cnt)
  obtain ⟨u,put,stored⟩ := put_exact b l live.input.dest count value
    ((matrix_bits z j c _ _).trans (modBits hw))
  let E := insert (q+b.val) work
  have sub : work ⊆ E := Finset.subset_insert ..
  have slot : E ⊆ loopWrites q n := Finset.insert_subset
    (Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩))
    Finset.subset_union_left
  have put' := put.enlarge (F := E) (by
    intro i hi
    simp [E, mem_work] at hi ⊢
    omega)
  have path := (step.enlarge sub).seq ((test'.enlarge sub).seq
    ((computed.enlarge (local_sub.trans sub)).seq put'))
  have all := path.enlarge slot
  have lo := l.dstHigh
  refine ⟨u,_,all.steps,by omega,⟨h.live.keep l all.frame, ?_, ?_⟩,all.frame,all.writes⟩
  · exact (put.frame _ (by simp; omega)).trans count
  · intro d hd
    rcases eq_or_lt_of_le hd with eq | lt
    · obtain rfl := Fin.ext eq
      exact stored
    · exact (path.frame _ (by simp [E, mem_work]; omega)).trans (h.done d lt)

theorem fill_run [NeZero P] (l : Layout W p q n) (h : Ready p q z j c s)
    (hj : j ≤ n) (hc : bits c ≤ 2*P.size+2) (hw : width P.size ≤ W.width) :
    Runs W fill s (fillTicks n) (loopWrites q n) (fun u => Stored u q (matrix z j c)) := by
  obtain ⟨v,init,count⟩ := init_exact l h.input.rank
  have start : Filling p q z j c (n*n) v :=
    ⟨h.work l init.frame,count,fun b hb => False.elim (by omega)⟩
  have ctrl : ctl ∈ loopWrites q n := Finset.mem_union_left _ (by simp [work])
  obtain ⟨u,k,path,rate,out,frame,pre⟩ := Runs.countdown (r := 46) (I := Filling p q z j c)
    l.room ctrl l.square start (fun _ _ a => a.count) (fun _ _ a => a.stable l)
    (fun r _ hr a => cell_run ⟨r,hr⟩ l a hj hc hw)
  have full := (init.enlarge Finset.subset_union_left).seq
    (show ExactRun W _ v u k (loopWrites q n) from ⟨path,frame,pre⟩)
  refine ⟨u,_,full.steps,Nat.add_le_add_left rate 1,?_,full.frame,full.writes⟩
  exact (Edge.tableAt_iff_flat (X := fun i k => matrix z j c i k)).mpr
    (fun b => out.done b (Nat.zero_le _))

#print axioms cell_run
#print axioms fill_run

end CVPRelease.KernelRAM

