import ExactCVP.ReleaseZeroMarksRoutes

/-! # Running the later route batch in the same host

The writer is invoked exactly once. Each supported seed is followed by a
deterministic decoder on its actual resident tape.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open Front (recordBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open TapeRAM (tapeOut tapeText tapeLaw tapeTicks tapeWrites)

variable {P : Program} {s z : State} {m : Memory} {C p k u : ℕ}

theorem append_call {α : Type} {law : PMF α} {W : Window}
    {out result : α → State} {j d n l : ℕ} {E A : Finset ℕ}
    (firstRun : TapeRAM.Call W P s j d E law out)
    (last : ∀ t, Span W P.length P (out t) (result t) n ∧
      (result t).pc = (out t).pc + l ∧ (result t).halted = false ∧
      WritePrefix P (out t) n A) :
    TapeRAM.Call W P s (j+n) (d+l) (E ∪ A) law result := by
  refine ⟨?_,?_,fun t => (last t).2.2.1,?_,firstRun.bounds.append firstRun.law ?_,?_⟩
  · rw [run_add,firstRun.law,PMF.bind_map]
    apply CVPRelease.Flow.bind_on
    intro t _
    exact (last t).1.run
  · intro t
    rw [(last t).2.1,firstRun.pc,Nat.add_assoc]
  · intro t
    rw [Nat.mul_add]
    have := firstRun.time t
    have := (last t).1.time
    omega
  · intro y hy
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (last t).1.prefix
  · intro i b v hv live op fetch a hit
    by_cases h : i < j
    · exact Finset.mem_union_left _ (firstRun.writes _ h _ hv live op fetch a hit)
    rw [show i = j+(i-j) by omega,run_add,firstRun.law,PMF.bind_map] at hv
    obtain ⟨t,_,h'⟩ := (PMF.mem_support_bind_iff ..).mp hv
    exact Finset.mem_union_right _ ((last t).2.2.2 (i-j) (by omega) v h' live op fetch a hit)

structure RouteCall (C p k u : ℕ) (P : Program) (s : State) (out : Seed p k u → State) : Prop where
  call : TapeRAM.Call (routeWindow C p k u) P s (routeTicks p k u) 75 (routeSet C p k u)
    (tapeLaw (recordBits 0 p k*u)) out
  result : ∀ t, Routed C p k u t (out t).mem
  stages : ∃ x, PickRow.Return (routeWindow C p k u) (block seedOps) s x 6 setupSet ∧
    run P 6 s = PMF.pure x ∧
    TapeRAM.TapeRun (routeWindow C p k u) P x (seedAddr C) (recordBits 0 p k*u) ∧
    ∀ t : Seed p k u, PickRow.Return (routeWindow C p k u) decode (tapeOut x t) (out t)
      (7+RouteTape.listTicks p k u) (decodeSet C p k u) ∧
      At P (tapeOut x t).pc (image decode (tapeOut x t).pc)

theorem routes_placed (hi : 256 < C) (a : RouteInput C p k u s.mem) (live : s.halted = false)
    (code : At P s.pc (image routes s.pc)) : ∃ out, RouteCall C p k u P s out := by
  let w := routeWindow C p k u
  let L := recordBits 0 p k*u
  obtain ⟨v,e,args,keep⟩ := seed_exact hi a
  obtain ⟨x,mem,start⟩ := PickRow.returning live e.steps e.frame e.writes
  subst v
  have head : At P s.pc (image (block seedOps) s.pc) := code.first
  have body : At P x.pc (image (.seq tapeText decode) x.pc) := start.pc ▸ code.second
  have span := start.placed P head _ (Pilot.B.drawPlacement_end head (by decide))
  have top : seedAddr C + L ≤ w.hi := RouteTape.list_room.tape (q := seedAddr C)
    (d := pathAddr C p k u) (e := auxAddr C p k u) (B := 0) (p := p) (k := k) (u := u)
  have writer := TapeRAM.tape_run (show 257 < seedAddr C by unfold seedAddr; omega)
    top args start.live body.first
  have each (t : Seed p k u) : ∃ z,
      PickRow.Return w decode (tapeOut x t) z (7+RouteTape.listTicks p k u) (decodeSet C p k u) ∧
      At P (tapeOut x t).pc (image decode (tapeOut x t).pc) ∧ Routed C p k u t z.mem := by
    have fr := writer.call.frame (TapeRAM.tapeLaw_mem t)
    have inv := keep.frame fr (Finset.Subset.trans Finset.subset_union_left
      Finset.subset_union_right) hi
    obtain ⟨b,g,res⟩ := decode_exact hi inv (writer.args t) (writer.resident t)
    obtain ⟨z,eq,r⟩ := PickRow.returning (writer.call.live t) g.steps g.frame g.writes
    have loc : (tapeOut x t).pc = x.pc+(lowered tapeText).size := writer.call.pc t
    exact ⟨z,r,loc ▸ body.second,eq.symm ▸ res⟩
  choose out done using each
  have last (t : Seed p k u) := (done t).1
  have endCode (t : Seed p k u) := (done t).2.1
  have tail : TapeRAM.Call w P x (tapeTicks L + (7+RouteTape.listTicks p k u)) (15+54)
      (tapeWrites (seedAddr C) L ∪ decodeSet C p k u) (tapeLaw L) out := by
    apply append_call writer.call
    intro t
    have placed := endCode t
    exact ⟨(last t).placed P placed _ (Pilot.B.drawPlacement_end placed (by decide)),
      (last t).pc,(last t).live,(last t).written P _ rfl (last t).start placed⟩
  exact ⟨out,tail.prepend span start.pc (start.written P _ rfl live head),
    fun t => (done t).2.2,x,start,span.run,writer,fun t => ⟨last t,endCode t⟩⟩

theorem routes_prefix (hi : 256 < C) (a : RouteInput C p k u m) :
    PrefixIn routes m (routeTicks p k u) (routeSet C p k u) := by
  rintro P s rfl live code
  obtain ⟨_,h⟩ := routes_placed hi a live code
  exact h.call.writes

variable {out : Seed p k u → State}

theorem RouteCall.frame (a : RouteCall C p k u P s out) (t : Seed p k u) :
    SameOutside (routeSet C p k u) s.mem (out t).mem :=
  a.call.frame (TapeRAM.tapeLaw_mem t)

theorem RouteCall.time (a : RouteCall C p k u P s out) (t : Seed p k u) :
    (out t).time ≤ s.time + routeCost C p k u P.length := by
  rw [routeCost,rate_eq]
  exact a.call.time t

theorem RouteCall.route (a : RouteCall C p k u P s out) (t : Seed p k u)
    (hi : 256 < C) (args : RouteInput C p k u s.mem) (live : s.halted = false)
    (code : At P s.pc (image routes s.pc)) :
    LeafBatch.Route P s.pc (out t).pc (routeSet C p k u) s (out t) (routeTicks p k u) := by
  obtain ⟨_,short⟩ := routes_placed hi args live (EndLeaf.short_at _ _)
  have loc := EndLeaf.local_control (count := routeTicks p k u) code
    (fun _ h _ mem => (short.call.prefix_safe h mem).1)
  apply LeafBatch.Route.of_run (a.call.physical (TapeRAM.tapeLaw_mem t)) (a.call.live t)
    a.call.writes
  intro j hj y hy
  obtain ⟨lo,up,_⟩ := loc.2 j hj y hy
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,routes_size] at up
  exact ⟨lo,by rw [a.call.pc]; exact up⟩

#print axioms append_call
#print axioms routes_placed
#print axioms routes_prefix
#print axioms RouteCall.time
#print axioms RouteCall.route

end CVPRelease.ZeroMarks
