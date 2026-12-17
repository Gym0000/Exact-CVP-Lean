import ExactCVP.ReleaseLeafBatchCoupling

/-! Indexing actual calls and proving preservation through the rest of the run. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open EndLeaf (Sample)
variable {x : Exit (List (Sample J.q))} {τ : PMF (Exit (List (Sample J.q)))}

/-- Split at a named chronological index, retaining the actual number
of ticks before and after the selected call. -/
theorem split_visits {is : List Unit} (a : Traverse.Path (draws J P) is s x)
    (first : Head J P i is.length s) (l : Fin x.value.length) :
    ∃ before after j u y, u ∈ (run P before s).support ∧
      Drawn J P (i+l.val) j u y ∧ y.value = x.value.get l ∧
      x.ticks = before+y.ticks+after ∧
      Route P J.pc (J.pc+565) (area J (i+l.val+1) j) y.state x.state after := by
  induction a generalizing i with
  | nil => exact Fin.elim0 l
  | @cons _ is s y z turn rest ih =>
    obtain ⟨ii,j,draw⟩ : ∃ ii j, Drawn J P ii j s y := turn.post
    obtain ⟨rfl,eq⟩ := first.unique draw.round.ends.1
    have size : j = is.length := (Nat.succ.inj eq).symm
    subst j
    change Fin (z.value.length+1) at l
    cases l using Fin.cases with
    | zero =>
      exact ⟨0,z.ticks,is.length,s,y,(PMF.mem_support_pure_iff ..).mpr rfl,draw,
        rfl,by simp,path_route (draw_path rest) draw.round.ends.2⟩
    | succ l =>
      obtain ⟨p,t,j,u,w,reach,call,val,ticks,suffix⟩ := ih draw.round.ends.2 l
      have next : u ∈ (run P (y.ticks+p) s).support := by
        rw [run_add,PMF.mem_support_bind_iff]
        exact ⟨y.state,turn.member,reach⟩
      have idx : i+1+l.val = i+l.succ.val := by rw [Fin.val_succ]; omega
      rw [idx] at call suffix
      refine ⟨y.ticks+p,t,j,u,w,next,call,val,?_,suffix⟩
      change y.ticks+z.ticks = _
      omega

/-- Between this head and the next, register 219 addresses record l.
The sample may be observed in the tape cells immediately after the pass.
The entire suffix, including the scan, excludes this record from its writes. -/
structure Visit (J : Job d r D c) (P : Program) (s : State)
    (x : Exit (List (Sample J.q))) (l : Fin x.value.length) : Prop where
  split : ∃ before after j u y, u ∈ (run P before s).support ∧
    Drawn J P l.val j u y ∧ y.value = x.value.get l ∧ x.ticks = before+y.ticks+after ∧
    Route P J.pc J.limit (area J (l.val+1) j) y.state x.state after

theorem Coupled.visit (a : Coupled J P s τ) (hx : x ∈ τ.support) (l : Fin x.value.length) :
    Visit J P s x l := by
  obtain ⟨y,hist,_,scan,elapsed,labels⟩ := a.recorded x hx
  obtain ⟨v,z,paid,first,path,off,val,ticks⟩ := hist.path
  have eq := labels.trans val
  let ix : Fin z.value.length := ⟨l.val,by rw [← eq]; exact l.isLt⟩
  obtain ⟨p,t,j,u,w,member,call,sample,spent,rest⟩ :=
    split_visits path (i := 0) (by rw [List.length_replicate]; exact first) ix
  rw [Nat.zero_add] at call rest
  have marked : z.value.get ix = x.value.get l := by
    simp only [List.get_eq_getElem,ix]
    simp [eq]
  have reach : u ∈ (run P (10+p) s).support := by
    rw [run_add,paid.returned,PMF.pure_bind]
    exact member
  let E := area J (l.val+1) j
  have sub : scanSet ⊆ E := fun _ h =>
    low_area (by have := (scan_low h).1; omega) (scan_low h).2
  have ctrl : ({256} : Finset ℕ) ⊆ E :=
    Finset.singleton_subset_iff.mpr (low_area (by decide) le_rfl)
  have exitPC : y.state.pc = J.pc+565 := by rw [off.path.pc,loop_size,off.start.pc]
  have leaveRoute := (Route.returning off.path off.start.code).mono
    (show J.pc ≤ z.state.pc by rw [off.start.pc]; omega)
    (show y.state.pc ≤ J.limit by rw [exitPC,Job.limit]; omega) ctrl
  have readRoute := (Route.charged scan.paid).mono (show J.pc ≤ y.state.pc by omega)
    (show x.state.pc ≤ J.limit by rw [scan.paid.pc,scan_size,exitPC,Job.limit]) sub
  refine ⟨10+p,t+3+J.loadTicks,j,u,w,reach,call,sample.trans marked,?_,?_⟩
  · omega
  · exact ((rest.mono le_rfl (by rw [Job.limit]; omega) (Finset.Subset.refl _)).seq
      leaveRoute).seq readRoute

/-- Every intermediate memory along the realized suffix still contains
the row. This includes later draws, all reverse steps, and the last scan. -/
theorem Visit.preserved {l : Fin x.value.length} (a : Visit J P s x l) (b : J.Layout) :
    let t := x.value.get l
    ∃ before after j u y states ops, u ∈ (run P before s).support ∧
      Drawn J P l.val j u y ∧ y.value = t ∧ x.ticks = before+y.ticks+after ∧
      u.mem 219 = (J.ptr l.val : ℤ) ∧ u.mem 101 = ((j+1 : ℕ) : ℤ) ∧
      Draw.observe J.a.src J.q.reader.count y.state = t ∧
      Trace P J.pc J.limit (area J (l.val+1) j) y.state x.state after states ops ∧
      ∀ k ≤ after, WordsAt (states k).mem (J.ptr l.val) (vw (J.q.reader.read J.q.M t)) := by
  intro t
  obtain ⟨p,n,j,u,y,member,call,sample,elapsed,rest⟩ := a.split
  obtain ⟨states,ops,tr⟩ := rest.trace
  have start := call.round.ends.1.ready
  refine ⟨p,n,j,u,y,states,ops,member,call,sample,elapsed,start.input.destPtr,
    start.saved.left,call.resident.trans sample,tr,?_⟩
  intro k hk
  have fr := (tr.between (Nat.zero_le k) hk).2
  rw [tr.start] at fr
  have words : WordsAt y.state.mem (J.ptr l.val) (vw (J.q.reader.read J.q.M y.value)) :=
    call.round.result.2.1
  have eq : y.value = t := sample
  rw [eq] at words
  apply CenterRAM.coord_fields.mpr
  intro h
  have lo : J.dst ≤ J.ptr l.val := Nat.le_add_right ..
  have hi : J.ptr l.val+h.val < J.ptr (l.val+1) := by rw [J.ptr_next]; omega
  exact (fr _ (area_before b (lo.trans (Nat.le_add_right ..)) hi)).trans
    (CenterRAM.coord_fields.mp words h)

#print axioms split_visits
#print axioms Coupled.visit
#print axioms Visit.preserved

end CVPRelease.LeafBatch
