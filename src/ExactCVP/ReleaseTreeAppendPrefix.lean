import ExactCVP.ReleaseTreeAppendLaw

/-! # Write prefixes before the earliest possible return -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open TreeEdge (batch)
variable {n : ℕ} {E : Finset ℕ} {xs : List (Vec (15*d+r))} {left : ℕ} {m : Memory}

private theorem online_sub {marks : List (Vec (15*d+r))} (len : marks.length = J.k)
    (h : RouteBatch.Valid (batch J a marks)) (t : (batch J a marks).Tape) :
    TreeEdge.onlineWrites (batch J a marks) t ⊆ edgeWrites J (TreeEdge.ceiling J a) := by
  let u := batch J a marks
  have eq : PeelRAM.ceiling (u.source t) a.B = TreeEdge.ceiling J a := by
    change u.free + (a.j+1)*(15*d+r) + 2*marks.length*((15*d+r)+10) + a.B*((15*d+r)+4) = _
    rw [TreeEdge.peelBase_eq len,len]; rfl
  intro q hit
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ?_,?_⟩
  · by_cases hi : 256 < q
    · obtain ⟨lo,top⟩ := TreeEdge.online_high t hi hit
      have lower : J.stop ≤ q := lo
      have upper : q < TreeEdge.ceiling J a := top.trans_le ((PeelRAM.free_le ..).trans_eq eq)
      exact Finset.mem_union_right _ (mem_rg.mpr ⟨lower,by omega⟩)
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  · rw [mem_rg]
    exact fun off => online_away h t off.1 off.2 hit

/-- Continuation rule over every producer history and every route tape.
The continuation receives the unspent part of the prefix duration. -/
theorem edge_prefix (b : J.Valid) (g : TreeEdge.Layout J a) (input : TreeEdge.Input J a s.mem)
    (pc : s.pc = J.pc) (on : s.halted = false) (code : At P s.pc (TreeEdge.image s.pc))
    (sub : edgeWrites J (TreeEdge.ceiling J a) ⊆ E)
    (next : ∀ y, TreeEdge.Branch J a P s y → WritePrefix P y.state (n-y.ticks) E) :
    WritePrefix P s n E := by
  apply TreeEdge.producer_prefix b input.leaf pc on (TreeEdge.sites code).1
  · intro i hit
    have off := (Finset.mem_sdiff.mp hit).2
    rw [mem_rg] at off
    exact sub (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hit,by rw [mem_rg]; omega⟩)
  intro x hist
  rw [pc] at code
  obtain ⟨_,here,there,_⟩ := TreeEdge.sites code
  obtain ⟨v,l⟩ := TreeEdge.link_history b.layout g input hist here
  have small : TreeEdge.regs ⊆ E := by
    intro q hit
    rw [TreeEdge.mem_regs] at hit
    exact sub (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))),by rw [mem_rg]; omega⟩)
  apply TreeEdge.prefix_det l.paid.returned (writePrefix_mono l.paid.stores small)
  rw [← l.pc] at there
  obtain ⟨out,final,dur,call⟩ := RouteBatch.online_placed l.valid l.input l.paid.live there
  have safe (t : (batch J a x.value).Tape) :=
    (online_sub (hist.result b.layout).length l.valid t).trans sub
  have writers : RouteBatch.writes (batch J a x.value) ⊆ E := by
    obtain ⟨t,_⟩ := (TapeRAM.tapeLaw (batch J a x.value).len).support_nonempty
    exact Finset.subset_union_left.trans (safe t)
  apply TreeEdge.prefix_cut (writePrefix_mono call.call.writes writers)
  intro w hw
  rw [call.call.law] at hw
  obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
  obtain ⟨_,_,trace⟩ := (TreeEdge.producer_route b.layout hist).trace
  have mem := (trace.between (Nat.zero_le _) le_rfl).1
  rw [trace.start,trace.finish,Nat.sub_zero] at mem
  have peel := (call.peel t).path.returned
  apply TreeEdge.prefix_det peel.span.run
    (writePrefix_mono peel.writes (Finset.subset_union_right.trans (safe t)))
  simpa only [Nat.sub_sub,Nat.add_assoc] using next _ (.done hist mem l there call t)

def arena (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) :=
  writes J a xs a.B (TreeEdge.ceiling J a)

def common (J : Job d r D c) (a : Args) := 2+(TreeEdge.common J a+(13+7))

theorem Path.minimum {x} (path : Path J a xs left P s x) (b : J.Layout) :
    common J a ≤ x.ticks := by
  cases path with
  | @done v z y _ p _ =>
    have low : 13 ≤ copyTicks (15*d+r) y.value.output.length := by rw [copy_formula]; omega
    exact Nat.add_le_add_left (Nat.add_le_add (p.minimum (inner_layout b))
      (Nat.add_le_add_right low _)) _

theorem until_return (b : J.Valid) (g : TreeEdge.Layout J a) (input : TreeEdge.Input J a s.mem)
    (res : Reserve J a xs left s.mem) (pc : s.pc = J.pc) (on : s.halted = false)
    (code : At P s.pc (image s.pc))
    (safe : ∀ x, Path J a xs left P s x → n ≤ x.ticks) : WritePrefix P s n (arena J a xs) := by
  obtain ⟨first,second,_⟩ := sites code
  obtain ⟨v,start⟩ := enter b.layout g input on first
  have mid : v.pc = s.pc+2 := start.move.next
  rw [← mid] at second
  apply TreeEdge.prefix_det start.move.run_eq
    (writePrefix_mono start.move.prefix_writes Finset.subset_union_left)
  have ok : (inner J).Valid := TreeEdge.relocate b _
  apply edge_prefix ok (inner_matrix g) start.input (mid.trans (by rw [pc]; rfl)) start.move.live
    second (Finset.subset_union_left.trans Finset.subset_union_right)
  intro y p
  obtain ⟨z,last⟩ := finish b.layout g res pc code start p
  have le : n ≤ 2+(y.ticks+(copyTicks (15*d+r) y.value.output.length+7)) :=
    safe _ (.done start p last)
  obtain ⟨w,copy,post⟩ := last.steps
  have smaller : AppendRoots.writes (cursor a.acc xs) (y.value.output.length*(15*d+r)) ⊆
      arena J a xs := by
    have lt := Nat.mul_le_mul_right (15*d+r) (p.output ok.layout).length
    intro q hit
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
    rw [AppendRoots.mem_writes] at hit ⊢
    omega
  apply TreeEdge.prefix_det copy.returned (writePrefix_mono copy.calls.2.2.1 smaller)
  have tail : Transfers.touched publish ⊆ arena J a xs :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  intro j hj
  change j < n-2-y.ticks-copyTicks (15*d+r) y.value.output.length at hj
  exact writePrefix_mono post.move.prefix_writes tail j (show j < 7 by omega)

theorem prefixIn (b : J.Valid) (g : TreeEdge.Layout J a) (i : TreeEdge.Input J a m)
    (res : Reserve J a xs left m) :
    PrefixIn program m (common J a) (arena J a xs) := by
  rintro P s rfl live code
  let K := {J with pc := s.pc}
  have ok : K.Valid := TreeEdge.relocate b _
  have lay : TreeEdge.Layout K a := ⟨g.high,g.below⟩
  have start : TreeEdge.Input K a s.mem :=
    ⟨⟨i.leaf.count,i.leaf.leaf⟩,⟨i.bank.dim,i.bank.cols,i.bank.level,i.bank.matrix,
      i.bank.quota,i.bank.prior,i.bank.acc,i.bank.remaining⟩,i.raw⟩
  have room : Reserve K a xs left s.mem := ⟨res.high,res.count,res.pending,res.room,res.words⟩
  exact until_return (J := K) (s := s) (n := common K a) ok lay start room rfl live code
    (fun _ p => p.minimum ok.layout)

#print axioms common
#print axioms edge_prefix
#print axioms until_return
#print axioms prefixIn
end CVPRelease.TreeAppend
