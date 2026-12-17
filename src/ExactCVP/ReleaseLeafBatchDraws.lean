import ExactCVP.ReleaseLeafBatchMeters

/-! Retaining the chronological random tapes as well as their images. -/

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
variable {t : Exit (Sample J.q)}

/-- Map a proof label only. No state or tick count is changed. -/
def label {α β : Type} (f : α → β) (x : Exit α) : Exit β := ⟨f x.value,x.state,x.ticks⟩

/-- Each label is the actual tape used in the deterministic suffix,
and is observable in the reused cells at the next loop head. -/
inductive Drawn (J : Job d r D c) (P : Program) (i j : ℕ) (s : State) :
    Exit (Sample J.q) → Prop where
  | made {y z : State} {ret : Sample J.q → State} {rev : Sample J.q → ℕ}
      (g : Guard J P i j s y)
      (e : FreshExecution P y J.q J.a J.p (J.ptr i) J.H J.Y ret rev)
      (t : Sample J.q) (back : Back J P i j (ret t) z) :
      Drawn J P i j s ⟨t,z,1+(TapeRAM.tapeTicks J.q.reader.count +
        EndLeaf.fuel (J.q.withTape t) (rev t) + 13)⟩

theorem Drawn.resident (h : Drawn J P i j s t) :
    Draw.observe J.a.src J.q.reader.count t.state = t.value := by
  cases h with
  | @made y z ret rev g e t back =>
    obtain ⟨_,_,_,_,out,_⟩ := e.returned t
    funext l
    have keep : z.mem (J.a.src+l.val) = (ret t).mem (J.a.src+l.val) := by
      apply back.frame
      intro bad
      have := (back_low bad).2
      have := e.layout.reader.srcHigh
      omega
    change Draw.observe _ _ z l = t l
    rw [Draw.observe,keep,Draw.tagged_ofFn_iff.mp out.tape l]
    change decide (Pilot.B.tag (t l) = 2) = t l
    cases t l <;> decide

theorem Drawn.round (h : Drawn J P i j s t) :
    Round J P i j s (label (J.q.reader.read J.q.M) t) := by
  cases h with
  | @made y z ret rev g e t back =>
    let raw : Exit (Sample J.q) :=
      ⟨t,ret t,TapeRAM.tapeTicks J.q.reader.count+EndLeaf.fuel (J.q.withTape t) (rev t)⟩
    let x := EndLeaf.mark (15*d+r) (J.ptr i) raw
    have hit : x ∈ (EndLeaf.exits J.q y (J.ptr i) ret rev).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨raw,(PMF.mem_support_map_iff ..).mpr
        ⟨t,TapeRAM.tapeLaw_mem t,rfl⟩,rfl⟩
    obtain ⟨_,_,_,_,out,_⟩ := e.returned t
    have eq : x.value = J.q.reader.read J.q.M t := funext out.all
    have r := Round.made g e hit back
    rw [eq] at r
    exact r

noncomputable def draws (J : Job d r D c) (P : Program) : Traverse.Body Unit (Sample J.q) :=
  ⟨P,⟨J.roundTicks,J.roundTime⟩,fun _ => TapeRAM.tapeLaw J.q.reader.count,
    fun xs s => ∃ i, Head J P i xs.length s,
    fun _ s y => ∃ i j, Drawn J P i j s y⟩

theorem draw_step (b : J.Valid) (P : Program) : Traverse.Step (draws J P) := by
  constructor
  rintro _ is s ⟨i,h⟩
  obtain ⟨y,g⟩ := guard_on b.layout h
  have input : FreshInput J.q J.a J.p (J.ptr i) y.mem := g.same.symm ▸ h.ready.input
  obtain ⟨ret,rev,e⟩ := EndLeaf.fresh_placed (b.layout.at_ptr i) b.positive b.original
    b.small b.fields input g.live g.code.first
  have bound := (J.fresh_bound (show i ≤ J.k by have := h.ready.total; omega)).1
  rw [← g.pc] at bound
  obtain ⟨ν,suffix,obs,tail⟩ := append_fixed (n := 13) (e.segment.weaken bound)
    (fun x z => Back J P i is.length x.state z) (by
      intro x hx
      have inLaw : EndLeaf.mark (15*d+r) (J.ptr i) x ∈
          (EndLeaf.exits J.q y (J.ptr i) ret rev).support :=
        (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
      obtain ⟨pc,on,_,_,_,fr,_,_,t,_,_,out⟩ := e.consumer.2.2 _ inLaw
      obtain ⟨z,back⟩ := go_back b.layout g pc on fr out
      exact ⟨z,back.span.run,back⟩)
  refine ⟨_,suffix.prepend g.span.run,?_,?_⟩
  · rw [PMF.map_comp]
    exact obs.trans (AfterDraw.marginal ..)
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨a,ha,back,ticks,val⟩ := tail w hw
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    have drawn : Drawn J P i is.length s (Exit.after 1 w) := by
      unfold Exit.after
      rw [val,ticks]
      exact .made g e t back
    exact ⟨⟨i+1,back.done⟩,⟨i,is.length,drawn⟩,drawn.round.result.2.2.2⟩

theorem draw_path {is : List Unit} {ts : Exit (List (Sample J.q))}
    (a : Traverse.Path (draws J P) is s ts) :
    Traverse.Path (visits J P) is s (label (List.map (J.q.reader.read J.q.M)) ts) := by
  induction a with
  | nil => exact .nil _
  | @cons a is s y z first _ ih =>
    obtain ⟨i,j,drew⟩ : ∃ i j, Drawn J P i j s y := first.post
    exact Traverse.Path.cons (D := visits J P) (i := a) (s := s) (is := is) (y := label (J.q.reader.read J.q.M) y)
      ⟨first.member,first.ready,⟨i,j,drew.round⟩,first.ticks,first.clock⟩ ih

noncomputable def tapeProduct (q : Request d r D c) (k : ℕ) :=
  (List.replicate k ()).mapM fun _ => TapeRAM.tapeLaw q.reader.count

theorem image_law (q : Request d r D c) (k : ℕ) :
    (tapeProduct q k).map (List.map (q.reader.read q.M)) = joint q k := by
  unfold tapeProduct joint
  induction List.replicate k () with
  | nil => rw [List.mapM_nil,List.mapM_nil]; exact PMF.pure_map _ _
  | cons _ xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    change PMF.map _ (PMF.bind _ _) = PMF.bind (PMF.map _ _) _
    rw [PMF.map_bind,PMF.bind_map]
    apply CVPRelease.Flow.bind_on
    intro t _
    rw [← ih]
    change PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
    rw [PMF.map_comp,PMF.map_comp]
    rfl

#print axioms Drawn.resident
#print axioms Drawn.round
#print axioms draw_step
#print axioms draw_path
#print axioms image_law

end CVPRelease.LeafBatch
