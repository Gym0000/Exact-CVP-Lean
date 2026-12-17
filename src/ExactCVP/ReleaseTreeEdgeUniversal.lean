import ExactCVP.ReleaseTreeEdgePhysical

/-! # Universal write prefixes for the stochastic loop

A continuation receives the unspent part of the requested prefix length.
The split at a writer handles every supported tape. At a loop head the
recursive call consumes one fewer row. This proof also applies to
prefixes for which some of the writers have not been reached yet.
-/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LeafBatch
variable {E : Finset ℕ} {i j k n : ℕ}

theorem prefix_cut (pre : WritePrefix P s k E)
    (next : ∀ v ∈ (run P k s).support, WritePrefix P v (n-k) E) :
    WritePrefix P s n E := by
  intro l hl v hv
  by_cases early : l < k
  · exact pre l early v hv
  rw [show l = k+(l-k) by omega,run_add,PMF.mem_support_bind_iff] at hv
  obtain ⟨w,hw,there⟩ := hv
  exact next _ hw _ (by omega) _ there

theorem prefix_det (ret : run P k s = PMF.pure z) (pre : WritePrefix P s k E)
    (next : WritePrefix P z (n-k) E) : WritePrefix P s n E := by
  apply prefix_cut pre
  intro v hv
  rw [ret,PMF.mem_support_pure_iff] at hv
  exact hv.symm ▸ next

private theorem back_stores {w : State} (live : w.halted = false) {dst : ℕ}
    (h : At P w.pc [.const ctl 1,.jmpPos ctl dst]) (ctrl : ctl ∈ E) :
    WritePrefix P w 2 E := by
  have first : P[w.pc]? = some (.const ctl 1) := by simpa using h 0 (by simp)
  have last : P[w.pc+1]? = some (.jmpPos ctl dst) := by simpa using h 1 (by simp)
  intro l hl u hu _ op fetch q hit
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
    obtain rfl := Option.some.inj (fetch.symm.trans first)
    exact (Option.some.inj hit) ▸ ctrl
  · rw [LinftySVP.Algorithm.run_one,LinftySVP.Algorithm.step_const P w ctl 1 live first] at hu
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
    obtain rfl := Option.some.inj (fetch.symm.trans last)
    cases hit

private theorem round_sub (lt : i < J.k) :
    markWrites J i 1 ⊆ markWrites J 0 J.k := by
  intro q h
  obtain ⟨inArea,away⟩ := Finset.mem_sdiff.mp h
  refine Finset.mem_sdiff.mpr ⟨?_,away⟩
  rcases Finset.mem_union.mp inArea with low | cell
  · exact Finset.mem_union_left _ low
  apply Finset.mem_union_right
  have bound := J.ptr_le (i := i+1) lt
  rw [J.ptr_next] at bound
  rw [mem_rg,one_mul] at cell
  rw [mem_rg,J.ptr_zero]
  unfold Job.stop Job.ptr at bound
  unfold Job.ptr at cell
  omega

private theorem turn_prefix (b : J.Valid) {is : List Unit}
    (h : Head J P i (is.length+1) s) (sub : markWrites J 0 J.k ⊆ E)
    (next : ∀ y, Traverse.Turn (visits J P) () is s y → Head J P (i+1) is.length y.state →
      WritePrefix P y.state (n-y.ticks) E) : WritePrefix P s n E := by
  obtain ⟨v,g⟩ := guard_on b.layout h
  have input : EndLeaf.FreshInput J.q J.a J.p (J.ptr i) v.mem := g.same.symm ▸ h.ready.input
  obtain ⟨ret,rev,e⟩ := EndLeaf.fresh_placed (b.layout.at_ptr i) b.positive b.original
    b.small b.fields input g.live g.code.first
  have tot := h.ready.total
  have cap := (J.fresh_bound (show i ≤ J.k by omega)).1
  rw [← g.pc] at cap
  have put : EndLeaf.freshWrites J.q J.a (J.ptr i) ⊆ E :=
    (fresh_subset b.layout).trans ((round_sub (by omega)).trans sub)
  have guardPre : WritePrefix P s 1 E := by
    have code : At P s.pc (fragment ctl (.whilePos 101 (lowered body)) s.pc) := h.code
    intro l hl w hw _ op fetch q hit
    obtain rfl : l = 0 := by omega
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hw
    obtain rfl := Option.some.inj (fetch.symm.trans code.whileParts.1)
    cases hit
  apply prefix_det g.span.run guardPre
  apply prefix_cut (writePrefix_mono e.draw.call.writes (Finset.subset_union_left.trans put))
  intro u hu
  rw [e.draw.call.law] at hu
  obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  obtain ⟨_,_,_,read⟩ := e.leaf t
  apply prefix_det read.paid.returned
    (writePrefix_mono read.paid.stores (Finset.subset_union_right.trans put))
  obtain ⟨le,phys,pc,on,result,frame,_⟩ := e.returned t
  obtain ⟨z,back⟩ := go_back b.layout g pc on frame result
  have finish : WritePrefix P (ret t) 13 E := by
    obtain ⟨w,moves,edge,_⟩ := back.moves
    have ctrl : ctl ∈ E :=
      sub (Finset.mem_sdiff.mpr ⟨low_area (by decide) le_rfl,by rw [mem_rg]; decide⟩)
    have small : nextSet ⊆ E := by
      intro q hq
      have range := back_low (Finset.mem_insert_of_mem hq)
      refine sub (Finset.mem_sdiff.mpr ⟨low_area range.1 range.2,?_⟩)
      simp only [nextSet,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg] at hq ⊢
      omega
    exact writePrefix_append moves.returned (writePrefix_mono moves.stores small)
      (back_stores moves.live edge ctrl)
  apply prefix_det back.span.run finish
  let m := TapeRAM.tapeTicks J.q.reader.count + EndLeaf.fuel (J.q.withTape t) (rev t)
  let y : Exit (Row (15*d+r)) := ⟨J.q.reader.read J.q.M t,z,1+(m+13)⟩
  have step : Round J P i is.length s y := (Drawn.made g e t back).round
  have member : z ∈ (run P (1+(m+13)) s).support := by
    rw [run_add,g.span.run,PMF.pure_bind,run_add,PMF.mem_support_bind_iff]
    exact ⟨_,phys,by rw [back.span.run,PMF.mem_support_pure_iff]⟩
  have cost : m ≤ J.leafTicks := le.trans cap
  have bound : 1+(m+13) ≤ J.roundTicks := by unfold Job.roundTicks; omega
  have turn : Traverse.Turn (visits J P) () is s y :=
    ⟨member,⟨i+1,back.done⟩,⟨i,is.length,step⟩,bound,step.result.2.2.2⟩
  have tail := next y turn back.done
  change WritePrefix P z (n-(1+(m+13))) E at tail
  unfold m at tail
  simpa only [Nat.sub_sub,Nat.add_assoc] using tail

theorem walk_prefix (b : J.Valid) {is : List Unit} (h : Head J P i is.length s)
    (sub : markWrites J 0 J.k ⊆ E)
    (next : ∀ y, Traverse.Path (visits J P) is s y → Head J P J.k 0 y.state →
      WritePrefix P y.state (n-y.ticks) E) : WritePrefix P s n E := by
  induction is generalizing i n s with
  | nil =>
    have hi : i = J.k := h.ready.total
    subst i
    exact next _ (.nil s) h
  | cons u is ih =>
    cases u
    apply turn_prefix b h sub
    intro y turn head
    apply ih head
    intro z path exit
    rw [Nat.sub_sub]
    exact next _ (.cons turn path) exit

/-- Continuation rule for the producer's universal write prefix. -/
theorem producer_prefix (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc)
    (on : s.halted = false) (code : At P s.pc (LeafBatch.image s.pc))
    (sub : markWrites J 0 J.k ⊆ E)
    (next : ∀ x, History J P s x → WritePrefix P x.state (n-x.ticks) E) :
    WritePrefix P s n E := by
  obtain ⟨v,paid,first⟩ := enter b.layout h pc on code
  have save : saveSet ⊆ E := by
    intro q hit
    rw [saveSet,mem_rg] at hit
    exact sub (Finset.mem_sdiff.mpr ⟨low_area (by omega) (by omega),by rw [mem_rg]; omega⟩)
  apply prefix_det paid.returned (writePrefix_mono paid.stores save)
  have start : Head J P 0 (List.replicate J.k ()).length v := by
    rw [List.length_replicate]; exact first
  apply walk_prefix b start sub
  intro y path head
  obtain ⟨z,off⟩ := leave b.layout head
  have ctrl : ({256} : Finset ℕ) ⊆ E :=
    Finset.singleton_subset_iff.mpr (sub (Finset.mem_sdiff.mpr
      ⟨low_area (by decide) le_rfl,by rw [mem_rg]; decide⟩))
  apply prefix_det off.span.run
    (writePrefix_mono (off.path.written P _ rfl head.live head.code) ctrl)
  rw [Nat.sub_sub,Nat.sub_sub]
  exact next ⟨y.value,z,10+(y.ticks+3)⟩ ⟨v,y,paid,first,path,off,rfl,rfl⟩

#print axioms prefix_cut
#print axioms walk_prefix
#print axioms producer_prefix

end CVPRelease.TreeEdge
