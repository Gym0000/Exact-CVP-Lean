import ExactCVP.ReleaseProjectBudget

/-! # From the resident, possibly unreduced state to the runtime-counted SVP site -/
namespace CVPRelease.ProjectBatch
open LinftySVP.Algorithm (State Program WellFormed bits run)
open Spec (Basis cvpBits svpBits)
open FlagImage (Budget Local Launch headPC batchPC reached top)
open FlagLayout (Bases)
open GramRebase (stageWidth cacheWidth current)
open ProjectRows (frontier q)
open Greedy (Tapes replay query)
open CVP.Parameters (Schedule Cost)

variable {m n L : ℕ} {H : Program} {s u : State} {b : Budget} {c : Schedule}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {a : Bases} {i : Fin n}

def slots (a : Bases) (m n k l : ℕ) : FlagImage.Slots :=
  let base := frontier a m n k
  let p := BatchSetup.p base m (n-k) n
  ⟨BatchSetup.F base m (n-k) n l,p,Issued.out p l,Issued.dst p l,
    q a m n k,base,BatchSetup.a base m (n-k) n,BatchSetup.score base m⟩

abbrev Projected (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (i : Fin n) (a : Bases) (u : State) :=
  ProjectRows.Result c (cvpBits A t).length a (current A t x i.val) (GramScale.rhs A t)
    (Twice.inputDen A t) i.val (stageWidth (cvpBits A t).length) (replay A x i.val).basis u.mem

theorem entry (result : Projected c A t x i a u) (lay : FlagLayout.Layout L m n a)
    (hm : n ≤ m) :
    BatchSetup.Entry (q a m n i.val) (frontier a m n i.val) n (FlagImage.scale A t x i)
      (FlagImage.instanceRows A t x i) (query A x i) u.mem := by
  have raw := result.toOutput
  have addr := raw.addresses lay i.isLt
  rw [raw.base,raw.next,Int.toNat_natCast,Int.toNat_natCast] at addr
  exact ⟨⟨raw.rows,raw.cols,raw.base,raw.denom,raw.next,result.header.rank⟩,
    by omega,by omega,Nat.sub_le ..,result.full,addr.1,by omega,
    raw.table,result.positive,result.represents,result.clean⟩

def cutFee (n L cap : ℕ) := 6800*(L+n+stageWidth L+cap+300+9)^7

theorem first (full : LinearIndependent ℚ A.col)
    (data : FlagImage.resident c A t x i.val a s) (limit : a.free ≤ top b.grow n (cvpBits A t).length)
    (live : s.halted = false) (pc : s.pc = 300)
    (here : Guest.Placed H s.pc (ProjectRows.program s.pc)) :
    let L := (cvpBits A t).length
    ∃ u, Local H s u (cutFee n L (top b.grow n L)) ∧ u.pc = 432 ∧
      ProjectRows.Preserved a m n i.val s.mem u.mem ∧ Projected c A t x i a u := by
  intro L
  have hn : n ≤ m := by simpa only [Module.finrank_pi,Fintype.card_fin] using full.fintype_card_le_finrank
  have small := GramRebase.stage_small t x full i.val
  have den := (CacheRAM.wire_den A t).2.trans ((InputBounds.length_le_W _).trans
    (show InputBounds.W L ≤ stageWidth L by unfold stageWidth; omega))
  have packed := GramRAM.packed_iff.mpr ⟨data.columns,data.rhs⟩
  obtain ⟨u,_,_,_,path,next,alive,_,kept,result,time,_⟩ :=
    ProjectRows.placed data.header data.layout packed data.clean i.isLt hn
      (GramRebase.at_stage t x full i.val) (Greedy.replay_represents A x full i.val).independent
      small den live here
  have size : a.free.size ≤ top b.grow n L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans limit
  have dim := (InputBounds.input full t).rows
  have bill : ProjectRows.fee a m n i.val (stageWidth L) s.pc ≤ cutFee n L (top b.grow n L) := by
    refine le_trans (ProjectRows.fee_poly i.isLt.le) ?_
    have num : s.pc.size ≤ 300 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans pc.le
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by unfold L at *; omega) _
  have count : ProjectRows.ticks m n i.val ≤ ProjectRows.fee a m n i.val (stageWidth L) s.pc :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨u,⟨⟨_,count.trans bill,path⟩,time.trans (Nat.add_le_add_left bill _),alive⟩,
    by rw [next,pc],kept,result⟩

theorem joined (full : LinearIndependent ℚ A.col)
    (data : FlagImage.resident c A t x i.val a s)
    (limit : a.free ≤ reached b.grow n (cvpBits A t).length i.val)
    (space : extra n (cvpBits A t).length ≤ b.reserve n (cvpBits A t).length)
    (work : fee (top b.grow) n (cvpBits A t).length ≤ b.pre n (cvpBits A t).length)
    (live : s.halted = false) (wf : WellFormed s) (pc : s.pc = 300)
    (here : Guest.Placed H 300 (program 300)) :
    let L := (cvpBits A t).length
    let l := (svpBits (query A x i)).length
    ∃ v, Local H s v (b.pre n L) ∧ v.pc = 615 ∧
      FlagImage.Keep a s v ∧
      a.free ≤ (slots a m n i.val l).scores ∧
      (slots a m n i.val l).bank ≤ a.free + b.reserve n L ∧
      v.mem 51 = ((slots a m n i.val l).bank:ℤ) ∧
      v.mem 52 = (((slots a m n i.val l).bank+(n-i.val):ℕ):ℤ) ∧
      BatchPick.Start (slots a m n i.val l).bank (slots a m n i.val l).wire
        (slots a m n i.val l).raw (slots a m n i.val l).decode (q a m n i.val)
        (frontier a m n i.val) (slots a m n i.val l).rows (slots a m n i.val l).scores
        (cacheWidth L) (Driver.rounds n) (FlagImage.instanceRows A t x i) (query A x i) v := by
  intro L l
  have high : a.free ≤ top b.grow n L :=
    limit.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i.val ≤ n+1)) _)
  unfold program at here
  obtain ⟨u,pre,mid,stable,project⟩ := first full data high live pc
    (H:=H) (by rw [pc];exact Compile.placed_left here)
  have hn : n ≤ m := by simpa only [Module.finrank_pi,Fintype.card_fin] using full.fintype_card_le_finrank
  have right := Compile.placed_right here
  rw [ProjectRows.length] at right
  obtain ⟨table,den⟩ := GramRebase.query_small t x full i
  obtain ⟨v,j,built⟩ := BatchSetup.placed (entry project data.layout hn) table
    pre.live (pre.well wf) (H:=H) (by rw [mid];exact right)
  have hm : m ≤ L := (InputBounds.input full t).rows
  have le := project_span (a:=a) hm i.isLt.le
  have operandBound : bits (FlagImage.scale A t x i)+cacheWidth L+1 ≤ operand L :=
    Nat.add_le_add_right (Nat.add_le_add_right den _) _
  have addr : (frontier a m n i.val).size ≤ top b.grow n L + projection n L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (le.trans (Nat.add_le_add_right high _))
  have num : u.pc.size ≤ 432 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans mid.le
  have bill := batch_time hm (Nat.sub_le n i.val) operandBound addr num
  let cost := BatchSetup.tickPoly L n (operand L) +
    BatchSetup.timePoly (top b.grow n L+projection n L) 432 L n n (operand L)
  have localRun : Local H u v cost := by
    have h := built.fuel
    have p := built.polynomial
    exact ⟨⟨j,h.trans ((Nat.le_add_right ..).trans bill),built.physical.law⟩,
      p.trans (Nat.add_le_add_left ((Nat.le_add_left ..).trans bill) _),built.physical.live⟩
  have joined := pre.join localRun
  obtain ⟨k,hk,path⟩ := joined.run
  have old := built.preserve (v:=v) (j:=j) le_rfl (by rw [built.physical.law];simp)
  have lower : a.free ≤ frontier a m n i.val := (Nat.le_add_right ..).trans (ProjectRows.cut_end a m i.isLt)
  have room := batch_space hm (Nat.sub_le n i.val) operandBound
  have endPtr := built.frontier
  refine ⟨v,⟨⟨k,hk.trans work,path⟩,joined.time.trans (Nat.add_le_add_left work _),joined.live⟩,
    by rw [built.pc,mid],⟨fun j lo hi => (old j (.inl ⟨lo,hi⟩)).trans (stable.registers j lo (by omega)),
      fun j lo hi => (old j (.inr ⟨lo,hi.trans_le lower⟩)).trans (stable.high j (by omega) hi)⟩,
    lower.trans (Nat.le_add_right ..),?_,built.ready.first,built.ready.second,built.handoff⟩
  exact (Nat.le_add_right ..).trans (endPtr.trans ((Nat.add_le_add le room).trans
    ((Nat.add_assoc ..).le.trans (Nat.add_le_add_left space _))))

#print axioms slots
#print axioms first
#print axioms joined
end CVPRelease.ProjectBatch
