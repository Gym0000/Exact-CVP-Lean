import ExactCVP.ReleaseZeroMarksCoins

/-! # Exact random-bit and memory budgets across the join -/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open Front (Bits recordBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {C p k u F n N B ticks price : ℕ} {P : Program} {s z : State}
    {yes : Text} {E : Finset ℕ} {m : Memory}
    {μ : PMF (MarkExit n)} {ν : PMF (Final n p k u)} {f : Bits B → Row n}

theorem routes_count (hi : 256 < C) (a : RouteInput C p k u s.mem) (live : s.halted = false)
    (code : At P s.pc (image routes s.pc)) :
    Counts P s (routeTicks p k u) (recordBits 0 p k*u) := by
  obtain ⟨v,e,args,keep⟩ := seed_exact hi a
  obtain ⟨x,mem,start⟩ := PickRow.returning live e.steps e.frame e.writes
  subst v
  have head : At P s.pc (image (block seedOps) s.pc) := code.first
  have body : At P x.pc (image (.seq TapeRAM.tapeText decode) x.pc) := start.pc ▸ code.second
  have pos : 257 < seedAddr C := by unfold seedAddr; omega
  have top : seedAddr C + recordBits 0 p k*u ≤ (routeWindow C p k u).hi :=
    RouteTape.list_room.tape (q := seedAddr C) (d := pathAddr C p k u)
      (e := auxAddr C p k u) (B := 0) (p := p) (k := k) (u := u)
  have draw := TapeRAM.tape_run pos top args start.live body.first
  have tail : Counts P x (TapeRAM.tapeTicks (recordBits 0 p k*u)+(7+RouteTape.listTicks p k u))
      (recordBits 0 p k*u+0) := by
    apply (tape_count pos top args start.live body.first).seq
    intro y hy
    rw [draw.call.law,PMF.mem_support_map_iff] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    have inv := keep.frame (draw.call.frame ht) (Finset.Subset.trans Finset.subset_union_left
      Finset.subset_union_right) hi
    obtain ⟨_,d,_⟩ := decode_exact hi inv (draw.args t) (draw.resident t)
    have site : At P (TapeRAM.tapeOut x t).pc (image decode (TapeRAM.tapeOut x t).pc) := by
      rw [draw.call.pc]
      exact body.second
    exact Counts.exactRun d (draw.call.live t) site rfl
  have count := (Counts.exactRun e live head rfl).thenRun (start.placed P head _ le_rfl).run tail
  rwa [Nat.zero_add] at count

theorem dirty_count (hi : 256 < F) (a : Args F n u s.mem) (live : s.halted = false)
    (code : At P s.pc (image writeZeros s.pc)) :
    Counts P s (writeTicks n u) 0 := by
  obtain ⟨_,e,_⟩ := write_exact hi a
  exact Counts.exactRun e live code rfl

theorem Empty.routeInput (h : Empty yes P s z F n u) (shape : Shape p k s.mem) :
    RouteInput (stop F n u) p k u z.mem :=
  ⟨⟨(h.path.frame 18 (by decide)).trans shape.group,
     (h.path.frame 19 (by decide)).trans shape.depth⟩,h.output.cursor,h.output.header.count⟩

theorem empty_full_count (hi : 256 < F) (a : Input 0 F n u s.mem)
    (fresh : Clean F s.mem) (shape : Shape p k s.mem) (live : s.halted = false)
    (code : At P s.pc (image (full yes) s.pc)) :
    Counts P s 9 0 ∧ Counts P s (9+routeTicks p k u) ((k+1)*(p+1)*u) := by
  obtain ⟨z,e⟩ := empty_placed (yes := yes) hi a fresh live code.first
  have placed : At P z.pc (image routes z.pc) := e.path.pc ▸ code.second
  have high : 256 < stop F n u := by unfold stop; omega
  have h := e.count.thenRun e.returned
    (routes_count high (e.routeInput shape) e.path.live placed)
  rw [Front.recordBits_eq,Nat.zero_add,Nat.zero_add] at h
  exact ⟨e.count,h⟩

theorem empty_full_prefix (yes : Text) (hi : 256 < F) (a : Input 0 F n u m)
    (fresh : Clean F m) (shape : Shape p k m) :
    PrefixIn (full yes) m (9+routeTicks p k u) (emptySet ∪ routeSet (stop F n u) p k u) := by
  rintro P s rfl live code
  obtain ⟨z,e⟩ := empty_placed (yes := yes) hi a fresh live code.first
  have placed : At P z.pc (image routes z.pc) := e.path.pc ▸ code.second
  have high : 256 < stop F n u := by unfold stop; omega
  have after := routes_prefix high (e.routeInput shape) P z rfl e.path.live placed
  exact writePrefix_append e.returned (writePrefix_mono e.writes Finset.subset_union_left)
    (writePrefix_mono after Finset.subset_union_right)

/-- The marks and all earlier high words are protected throughout routing. -/
theorem Handoff.during (h : Handoff yes P s F n u p k ticks price E f μ ν)
    (hi : 256 < F) (y : Final n p k u) (hy : y ∈ ν.support)
    {j : ℕ} (hj : j ≤ routeTicks p k u) {v : State}
    (hv : v ∈ (run P j y.value.1.state).support) :
    LeafBatch.read n v.mem = y.value.1.value ∧
    ∀ l, 256 < l → l ≤ stop F n u → v.mem l = y.value.1.state.mem l := by
  obtain ⟨hx,_,_,_,_,_,_,_,out,r,_⟩ := h.returns y hy
  have frame := r.call.writes.frame j hj _ hv
  have d := (h.producer.done _ hx).rows
  obtain ⟨head,_,data,_⟩ := retained hi d frame
  have high : 256 < stop F n u := by unfold stop; omega
  exact ⟨head.read d.length data,fun l lo b => frame l (route_out high (by omega))⟩

theorem Handoff.account (h : Handoff yes P s F n u p k ticks price E f μ ν)
    (y : Final n p k u) (hy : y ∈ ν.support) :
    let T := price+routeCost (stop F n u) p k u P.length
    y.ticks ≤ ticks + routeTicks p k u ∧ y.state ∈ (run P y.ticks s).support ∧
    ∃ q ops, LeafBatch.Trace P s.pc y.state.pc (E ∪ routeSet (stop F n u) p k u)
      s y.state y.ticks q ops ∧
      y.state.time = s.time + ∑ i ∈ Finset.range y.ticks, instructionCost (q i).mem (ops i) ∧
      (∑ i ∈ Finset.range y.ticks, instructionCost (q i).mem (ops i)) ≤ T ∧
      y.state.peak = max s.peak ((Finset.range y.ticks).sup fun i => space (q (i+1)).mem) := by
  obtain ⟨_,_,_,_,_,_,bound,path,_⟩ := h.returns y hy
  obtain ⟨q,ops,tr⟩ := path.trace
  exact ⟨h.segment.bounded y hy,h.segment.physical y hy,q,ops,tr,tr.fees bound⟩

theorem empty_full_high (hi : 256 < F) (a : Input 0 F n u s.mem)
    (fresh : Clean F s.mem) (shape : Shape p k s.mem) (live : s.halted = false)
    (code : At P s.pc (image (full yes) s.pc))
    {j : ℕ} (hj : j ≤ 9+routeTicks p k u) {y : State} (hy : y ∈ (run P j s).support) :
    ∀ l, 256 < l → l ≤ stop F n u → y.mem l = s.mem l := by
  have pre := empty_full_prefix yes hi a fresh shape P s rfl live code
  have high : 256 < stop F n u := by unfold stop; omega
  intro l lo up
  apply pre.frame j hj _ hy
  rw [Finset.mem_union,not_or]
  exact ⟨fun b => lo.not_ge (empty_low b),route_out high (by omega)⟩

#print axioms routes_count
#print axioms dirty_count
#print axioms empty_full_count
#print axioms empty_full_prefix
#print axioms empty_full_high
#print axioms Handoff.during
#print axioms Handoff.account

end CVPRelease.ZeroMarks
