import ExactCVP.ReleaseLeafBatchRound

/-! A runtime countdown with one conditional law at every reachable loop head. -/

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

/-- The remaining list is a proof index. The program reads just the
decreasing count in 101, independently of all preceding sample values. -/
noncomputable def visits (J : Job d r D c) (P : Program) :
    Traverse.Body Unit (Row (15*d+r)) :=
  ⟨P,⟨J.roundTicks,J.roundTime⟩,fun _ => law J.q,
    fun xs s => ∃ i, Head J P i xs.length s,
    fun _ s y => ∃ i j, Round J P i j s y⟩

noncomputable def joint (q : Request d r D c) (k : ℕ) :=
  (List.replicate k ()).mapM fun _ => (TapeRAM.tapeLaw q.reader.count).map (q.reader.read q.M)

theorem step (b : J.Valid) (P : Program) : Traverse.Step (visits J P) := by
  constructor
  rintro _ is s ⟨i,h⟩
  obtain ⟨μ,seg,dist,post⟩ := iteration b h
  refine ⟨μ,seg,dist,fun y hy => ?_⟩
  have a := post y hy
  exact ⟨⟨i+1,a.ends.2⟩,⟨i,is.length,a⟩,a.result.2.2.2⟩

/-- A witness for every loaded word of a whole record, retained under
later calls. The bound is independent of its sampled value. -/
structure Stored (J : Job d r D c) (i : ℕ) (xs : List (Row (15*d+r))) (m : Memory) : Prop where
  words : WordsAt m (J.ptr i) (xs.flatMap vw)
  small : ∀ z ∈ xs.flatMap vw, bits z ≤ J.W.width

variable {xs : List (Row (15*d+r))} {x : Exit (List (Row (15*d+r)))}

theorem Stored.frame (a : Stored J i xs m) (b : J.Layout)
    (fr : ∀ l, 256 < l → u l = m l) : Stored J i xs u :=
  ⟨fun t => (fr _ (b.high.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans
    (a.words t),a.small⟩

theorem Stored.cons (b : J.Layout) (a : Stored J (i+1) xs u)
    {v : Row (15*d+r)} (w : WordsAt m (J.ptr i) (vw v))
    (small : ∀ l, bits (v l) ≤ J.W.width)
    (fr : SameOutside (area J (i+1) j) m u) : Stored J i (v::xs) u := by
  have keep : WordsAt u (J.ptr i) (vw v) := by
    apply CenterRAM.coord_fields.mpr
    intro l
    have lo : J.dst ≤ J.ptr i := Nat.le_add_right ..
    have hi : J.ptr i+l.val < J.ptr (i+1) := by rw [J.ptr_next]; omega
    exact (fr _ (area_before b (lo.trans (Nat.le_add_right ..)) hi)).trans
      (CenterRAM.coord_fields.mp w l)
  constructor
  · rw [List.flatMap_cons,ReverseRAM.array_append,show (vw v).length = 15*d+r from List.length_ofFn,
      ← J.ptr_next]
    exact ⟨keep,a.words⟩
  · intro z hz
    rw [List.flatMap_cons,List.mem_append] at hz
    rcases hz with head | tail
    · obtain ⟨l,rfl⟩ := List.mem_ofFn.mp head
      exact small l
    · exact a.small _ tail

theorem Head.unique {l t : ℕ} (h : Head J P i j s) (g : Head J P l t s) : i = l ∧ j = t := by
  have := h.ready.saved.left.symm.trans g.ready.saved.left
  have := h.ready.total
  have := g.ready.total
  omega

/-- The whole history follows the actual order of the returned list.
The frame for the suffix starts strictly beyond the first record when
the rank is positive. At rank zero it contains no output cells. -/
theorem accumulate {is : List Unit} (b : J.Layout) (path : Traverse.Path (visits J P) is s x)
    (start : Head J P i is.length s) :
    Head J P J.k 0 x.state ∧ SameOutside (area J i is.length) s.mem x.state.mem ∧
      Stored J i x.value x.state.mem := by
  induction path generalizing i with
  | nil s =>
    have hi : i = J.k := start.ready.total
    subst i
    exact ⟨start,SameOutside.refl _ _,wordsAt_nil _ _,by simp⟩
  | @cons a is s y z first _ ih =>
    obtain ⟨l,t,one⟩ : ∃ l t, Round J P l t s y := first.post
    obtain ⟨rfl,eq⟩ := start.unique one.ends.1
    have same : t = is.length := (Nat.succ.inj eq).symm
    subst t
    obtain ⟨finish,fr,stored⟩ := ih one.ends.2
    obtain ⟨before,w,small,_⟩ := one.result
    refine ⟨finish,?_,stored.cons b w small fr⟩
    rw [List.length_cons,area_cons]
    exact before.union_trans fr

/-- Retain both pieces of deterministic control around the traversal. -/
structure History (J : Job d r D c) (P : Program) (s : State)
    (x : Exit (List (Row (15*d+r)))) : Prop where
  execution : ∃ y z, Paid J P (block saveOps) s y 10 saveSet ∧ Head J P 0 J.k y ∧
    Traverse.Path (visits J P) (List.replicate J.k ()) y z ∧
    Leave J P J.k z.state x.state ∧ x.value = z.value ∧ x.ticks = 10 + (z.ticks + 3)

structure Batch (J : Job d r D c) (P : Program) (s : State)
    (μ : PMF (Exit (List (Row (15*d+r))))) : Prop where
  segment : Segment P s J.ticks μ
  distribution : μ.map Exit.value = joint J.q J.k
  path : ∀ x ∈ μ.support, History J P s x

theorem walk (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) : ∃ μ, Batch J P s μ := by
  obtain ⟨y,paid,first⟩ := enter b.layout h pc live code
  have ready : (visits J P).ready (List.replicate J.k ()) y :=
    ⟨0,by rw [List.length_replicate]; exact first⟩
  obtain ⟨μ,e⟩ := Traverse.walk (step b P) ready
  have seg : Segment P y (J.k*J.roundTicks) μ := by
    have r := e.segment
    rw [List.length_replicate] at r
    exact r
  obtain ⟨ν,done,dist,post⟩ := append_fixed (n := 3) seg
    (fun x z => Leave J P J.k x.state z) (by
      intro x hx
      obtain ⟨i,last⟩ : ∃ i, Head J P i 0 x.state := (e.valid x hx).at_end ready
      have hi : i = J.k := last.ready.total
      subst i
      obtain ⟨z,off⟩ := leave b.layout last
      exact ⟨z,off.span.run,off⟩)
  refine ⟨_,done.prepend paid.returned,?_,?_⟩
  · rw [PMF.map_comp]
    exact dist.trans e.law
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    obtain ⟨z,hz,off,ticks,val⟩ := post v hv
    exact ⟨y,z,paid,first,e.valid z hz,off,val,congrArg (10+·) ticks⟩

/-- All source arrays and a rearmed leaf ABI are available at exit.
Its destination is the first word after the whole batch. -/
structure Result (J : Job d r D c) (s : State) (x : Exit (List (Row (15*d+r)))) : Prop where
  pc : x.state.pc = J.pc+565
  live : x.state.halted = false
  ready : Ready J J.k 0 x.state.mem
  length : x.value.length = J.k
  data : Stored J 0 x.value x.state.mem
  frame : SameOutside (area J 0 J.k) s.mem x.state.mem
  clock : x.state.time ≤ s.time+J.time

theorem History.result (a : History J P s x) (b : J.Layout) : Result J s x := by
  obtain ⟨y,z,paid,first,path,off,val,_⟩ := a.execution
  obtain ⟨_,mid,stored⟩ := accumulate b path (i := 0) (by rw [List.length_replicate]; exact first)
  obtain ⟨len,_,time⟩ := path.bound
  rw [List.length_replicate] at mid len time
  have sub : saveSet ⊆ area J 0 J.k := by
    intro l hl
    rw [saveSet,mem_rg] at hl
    exact low_area (by omega) (by omega)
  have ctrl : ({256} : Finset ℕ) ⊆ area J 0 J.k :=
    Finset.singleton_subset_iff.mpr (low_area (by decide) le_rfl)
  refine ⟨by rw [off.path.pc,loop_size,off.start.pc],off.path.live,off.ready,
    val ▸ len,?_,((paid.frame.mono sub).trans mid).trans (off.path.frame.mono ctrl),?_⟩
  · rw [val]
    exact stored.frame b fun l hi => off.path.frame l (by simp; omega)
  · have save := paid.cost
    have stop : x.state.time ≤ z.state.time + J.rate*3 := by rw [J.rate_eq]; exact off.span.time
    change z.state.time ≤ y.time + J.k*J.roundTime at time
    unfold Job.time
    omega

#print axioms step
#print axioms accumulate
#print axioms walk
#print axioms History.result

end CVPRelease.LeafBatch
