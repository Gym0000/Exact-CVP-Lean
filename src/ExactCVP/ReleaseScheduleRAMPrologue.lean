import ExactCVP.ReleaseScheduleRAMWidth

/-! # Initialization from the nine caller words -/
namespace CVPRelease.ScheduleRAM

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FullTile (Locations)

variable {a b c d T B : ℕ} {m u : Memory} {l : Locations} {H : Program} {s : State}

theorem save_checked (r : Inputs l a b c d T m) (w : InputWidths l a b c d T B) :
    ∃ u, Checked B saveOps m u prologueWrites ∧ u 20 = 0 ∧ Saved l a b c d T u := by
  have safe : safeBlock (window B) saveOps m := by
    simp [saveOps,safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,r.lenX,r.lenY,r.lenZ,r.stride,r.side,r.x,r.y,r.z,
      w.aBits,w.bBits,w.cBits,w.dBits,w.tBits,w.xBits,w.yBits,w.zBits,zero_width]
    simp [window]
  have writes : writesIn prologueWrites saveOps m := by
    simp [saveOps,writesIn,Named.Op.lower,Op.writeAddress,mem_prologueWrites]
  refine ⟨_,⟨safe,writes,rfl⟩,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp [saveOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,
      r.lenX,r.lenY,r.lenZ,r.stride,r.side,r.x,r.y,r.z]

theorem ceiling_word {N : ℕ} (hn : 0 < N) (ht : 0 < T) :
    ((N : ℤ) - 1) / (T : ℤ) + 1 = (blocks N T : ℤ) := by
  rw [Chunks.blocks_eq_succ hn ht,Int.natCast_succ,Int.natCast_ediv,
    show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]

theorem ceilings_checked (h : Positive a b c T) (r : Inputs l a b c d T m)
    (w : InputWidths l a b c d T B) :
    ∃ u, Checked B ceilingOps m u (insert 21 (rg 152 3)) ∧ Counts a b c T u := by
  have ax := Chunks.count_widths h.ha h.ht
  have ay := Chunks.count_widths h.hb h.ht
  have az := Chunks.count_widths h.hc h.ht
  have safe : safeBlock (window B) ceilingOps m := by
    simp [ceilingOps,safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,r.lenX,r.lenY,r.lenZ,r.side,
      w.aBits,w.bBits,w.cBits,w.tBits,one_width,
      ax.2.1.trans w.aBits, ax.2.2.1.trans w.aBits,
      ay.2.1.trans w.bBits, ay.2.2.1.trans w.bBits,
      az.2.1.trans w.cBits, az.2.2.1.trans w.cBits]
    simp [window]
  have writes : writesIn (insert 21 (rg 152 3)) ceilingOps m := by
    simp [ceilingOps,writesIn,Named.Op.lower,Op.writeAddress]
  refine ⟨_,⟨safe,writes,rfl⟩,⟨?_,?_,?_⟩⟩ <;>
    simp [ceilingOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,
      r.lenX,r.lenY,r.lenZ,r.side,ceiling_word h.ha h.ht,ceiling_word h.hb h.ht,
      ceiling_word h.hc h.ht]

theorem total_checked (h : Positive a b c T) (r : Counts a b c T m) (zero : m 20 = 0)
    (w : CountWidths a b c T B) :
    ∃ u, Checked B totalOps m u {141,150,151,155,156} ∧
      Active a b c T 0 u ∧ u 141 = 0 := by
  have inner : (blocks b T : ℤ) * blocks c T = (slab b c T : ℤ) := (Nat.cast_mul ..).symm
  have total : (blocks a T : ℤ) * slab b c T = (count a b c T : ℤ) := (Nat.cast_mul ..).symm
  have safe : safeBlock (window B) totalOps m := by
    simp [totalOps,safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,r.x,r.y,r.z,zero,inner,total,w.x,w.y,w.z,
      w.inner,w.total,zero_width]
    simp [window]
  have writes : writesIn {141,150,151,155,156} totalOps m := by
    simp [totalOps,writesIn,Named.Op.lower,Op.writeAddress]
  have path : Checked B totalOps m (evalBlock totalOps m) {141,150,151,155,156} :=
    ⟨safe,writes,rfl⟩
  have keep : Counts a b c T (evalBlock totalOps m) :=
    ⟨(path.frame _ (by decide)).trans r.x,(path.frame _ (by decide)).trans r.y,
     (path.frame _ (by decide)).trans r.z⟩
  refine ⟨_,path,⟨⟨⟨keep,?_,?_⟩,?_,?_,Nat.zero_le _⟩,?_⟩,?_⟩ <;>
    simp [totalOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,r.x,r.y,r.z,
      zero,inner,total,h.count_pos]

/-- The first visit is enabled, with an empty incumbent and the full schedule. -/
structure Started (l : Locations) (a b c d T : ℕ) (m : Memory) : Prop where
  input : Inputs l a b c d T m
  saved : Saved l a b c d T m
  active : Active a b c T 0 m
  empty : m 141 = 0

theorem Started.full (r : Started l a b c d T m) :
    Remaining m (Split.schedule a b c T) := by
  simpa only [List.drop_zero] using r.active.cur.remaining

theorem prologue_checked (h : Positive a b c T) (r : Inputs l a b c d T m)
    (bound : prologueWidth l a b c d T ≤ B) :
    ∃ u, Checked B prologueOps m u prologueWrites ∧ Started l a b c d T u := by
  have w := inputWidths bound
  have ix : indexWidth a b c ≤ B := by unfold prologueWidth at bound; omega
  obtain ⟨x,p,z,saved⟩ := save_checked r w
  have rx := r.keep (u := x) (fun j hj => p.frame j (by rw [mem_prologueWrites]; omega))
  obtain ⟨y,q,counts⟩ := ceilings_checked h rx w
  have zy := (q.frame 20 (by decide)).trans z
  obtain ⟨u,t,act,flag⟩ := total_checked h counts zy (countWidths h ix)
  have qsub : insert 21 (rg 152 3) ⊆ prologueWrites := by
    intro j hj
    simp only [Finset.mem_insert,mem_rg] at hj
    rw [mem_prologueWrites]
    omega
  have tsub : ({141,150,151,155,156} : Finset ℕ) ⊆ prologueWrites := by decide
  have all := p.append ((q.enlarge qsub).append (t.enlarge tsub))
  refine ⟨u,all,r.keep (fun j hj => all.frame j (by rw [mem_prologueWrites]; omega)),
    saved.keep ?_,act,flag⟩
  intro j lo hi
  exact (t.frame j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
    (q.frame j (by simp only [Finset.mem_insert,mem_rg]; omega))

theorem prologue_runs (h : Positive a b c T) (r : Inputs l a b c d T m) :
    Runs (window (prologueWidth l a b c d T)) prologue m 24 prologueWrites
      (Started l a b c d T) := by
  obtain ⟨_,path,out⟩ := prologue_checked h r le_rfl
  exact path.runs rfl out

theorem prologue_placed (h : Positive a b c T) (r : Inputs l a b c d T s.mem)
    (live : s.halted = false) (here : Guest.Placed H s.pc (code prologue s.pc)) :
    ∃ t, Return H prologueOps (prologueWidth l a b c d T) 24 prologueWrites s t ∧
      Started l a b c d T t.mem := by
  obtain ⟨_,path,out⟩ := prologue_checked h r le_rfl
  obtain ⟨t,mv,mem⟩ := path.placed rfl prologue_size (by decide) rfl live here
  exact ⟨t,mv,mem.symm ▸ out⟩

#print axioms prologue_checked
#print axioms prologue_runs
#print axioms prologue_placed

end CVPRelease.ScheduleRAM
