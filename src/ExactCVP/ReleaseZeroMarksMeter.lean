import ExactCVP.ReleaseZeroMarksBatch

/-! # Exact coin counts at sample-dependent stopping times

A realized path witnesses the coin budget at the very state and tick
where the sample returned. The next sample can have a different duration.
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

open LinftySVP.Algorithm (step run_one)
open LeafBatch (Job Round Head History)

/-- Count the actual fetches on a supported path to a particular return. -/
inductive Spent (P : Program) : State → State → ℕ → ℕ → Prop where
  | nil (s : State) : Spent P s s 0 0
  | cons {s y z : State} {n a : ℕ} (move : y ∈ (step P s).support)
      (rest : Spent P y z n a) : Spent P s z (n+1) (coins P[s.pc]? + a)

variable {P : Program} {s y z : State} {i j n a b k : ℕ} {W : Window} {t : Text}
    {E : Finset ℕ} {d r D c : ℕ} {J : Job d r D c}

namespace Spent

theorem seq (h : Spent P s y n a) (g : Spent P y z k b) : Spent P s z (n+k) (a+b) := by
  induction h with
  | nil => simpa only [Nat.zero_add] using g
  | cons move _ ih =>
    rw [Nat.succ_add,Nat.add_assoc]
    exact .cons move (ih g)

theorem path (h : Spent P s z n a) :
    ∃ q : ℕ → State, q 0 = s ∧ q n = z ∧
      (∀ i < n, q (i+1) ∈ (step P (q i)).support) ∧
      (∑ i ∈ Finset.range n, coins P[(q i).pc]?) = a := by
  induction h with
  | nil s => exact ⟨fun _ => s,rfl,rfl,by simp,by simp⟩
  | @cons s y z n a move _ ih =>
    obtain ⟨q,start,finish,next,count⟩ := ih
    refine ⟨fun j => Nat.casesOn j s q,rfl,finish,?_,?_⟩
    · rintro (_|i) hi
      · change q 0 ∈ (step P s).support
        rwa [start]
      · exact next i (by omega)
    · rw [Finset.sum_range_succ']
      change (∑ i ∈ Finset.range n, coins P[(q i).pc]?) + coins P[s.pc]? = _
      rw [count,Nat.add_comm]

theorem exists_count (hz : z ∈ (run P n s).support) : ∃ a, Spent P s z n a := by
  induction n generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨y,move,next⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨_,rest⟩ := ih next
    exact ⟨_,.cons move rest⟩

theorem fixed_run (h : Counts P s n a) (hz : z ∈ (run P n s).support) : Spent P s z n a := by
  obtain ⟨b,r⟩ := exists_count hz
  obtain ⟨q,start,_,next,count⟩ := r.path
  rwa [← (h q start next).symm.trans count] at r

theorem pure_run (h : Counts P s n a) (hz : run P n s = PMF.pure z) : Spent P s z n a :=
  fixed_run h (by rw [hz,PMF.mem_support_pure_iff])

theorem jump {reg dst : ℕ} (get : P[s.pc]? = some (.jmpPos reg dst))
    (hz : run P 1 s = PMF.pure z) : Spent P s z 1 0 :=
  pure_run (Counts.single get) hz

private theorem quiet (t : LinftySVP.Algorithm.Structured.Stmt) (pc : ℕ) :
    (LinftySVP.Algorithm.Structured.locations ctl t pc).all
      (fun e => coins (some e.instruction) == 0) = coinFree t := by
  induction t generalizing pc with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb => simp [LinftySVP.Algorithm.Structured.locations,coinFree,ha,hb]
  | ifPos r a b ha hb =>
    simp only [LinftySVP.Algorithm.Structured.locations,List.all_append,List.all_cons,List.all_nil,
      ha,hb,coinFree]
    simp [coins,LinftySVP.Algorithm.Structured.Event.instruction,
      LinftySVP.Algorithm.Structured.Op.instruction,Bool.and_comm]
  | whilePos r b hb =>
    simp only [LinftySVP.Algorithm.Structured.locations,List.all_append,List.all_cons,List.all_nil,
      hb,coinFree]
    simp [coins,LinftySVP.Algorithm.Structured.Event.instruction,
      LinftySVP.Algorithm.Structured.Op.instruction]

theorem paid (h : PickRow.Charged W P t s z n a b E) (det : coinFree (lowered t) = true) :
    Spent P s z n 0 := by
  have e : Edge.ExactRun W t s.mem z.mem n E := ⟨h.steps,h.frame,h.written⟩
  refine pure_run (Counts.exactRun e h.start h.atPC ?_) h.returned
  rw [image,LinftySVP.Algorithm.Structured.fragment,List.all_map]
  exact (quiet _ _).trans det

theorem leave (off : LeafBatch.Leave J P i s z) : Spent P s z 3 0 := by
  have site : At P s.pc (fragment ctl (.whilePos 101 (lowered LeafBatch.body)) s.pc) :=
    off.start.code
  obtain ⟨head,last,_,_⟩ := site.whileParts
  let v := testState 101 (s.pc+3) s
  have zero := off.start.ready.saved.left
  have pc : v.pc = s.pc+1 := by
    simp [v,LinftySVP.Algorithm.Structured.testState_pc,zero]
  have firstRun : run P 1 s = PMF.pure v := test_run off.start.live head
  exact pure_run ((Counts.single head).thenRun firstRun (Counts.edge rfl (pc.symm ▸ last)))
    off.span.run

theorem round {x : Exit (Row (15*d+r))} (a : Round J P i j s x) :
    Spent P s x.state x.ticks J.q.reader.count := by
  obtain ⟨v,ret,rev,t,g,e,_,ticks,back⟩ := a.realization
  have site : At P s.pc (fragment ctl (.whilePos 101 (lowered LeafBatch.body)) s.pc) :=
    g.start.code
  have guardRun := jump site.whileParts.1 g.span.run
  have src := e.layout.reader.srcHigh
  have draw := fixed_run (tape_count src (W := Draw.tightWindow _ J.q.reader.count src)
    le_rfl e.input.draw g.live g.code.first.first) (e.draw.call.physical (TapeRAM.tapeLaw_mem t))
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  have reader := paid leaf.paid EndLeaf.text_clean
  obtain ⟨w,moves,edge,eq⟩ := back.moves
  have transferRun : Spent P w x.state 2 0 := by
    rw [eq]
    exact pure_run (Counts.edge moves.live edge) (run_transfer P ctl _ w moves.live edge)
  have both := guardRun.seq ((draw.seq reader).seq ((paid moves rfl).seq transferRun))
  rw [ticks]
  simpa only [Nat.add_zero,Nat.zero_add] using both

theorem walk {is : List Unit} {x : MarkExit (15*d+r)}
    (path : Traverse.Path (LeafBatch.visits J P) is s x) :
    Spent P s x.state x.ticks (J.q.reader.count*is.length) := by
  induction path with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact .nil _
  | @cons a is s x y first _ ih =>
    obtain ⟨i,j,h⟩ : ∃ i j, Round J P i j s x := first.post
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (J.q.reader.count * is.length)]
    exact (round h).seq ih

theorem batch {x : MarkExit (15*d+r)} (a : History J P s x) :
    Spent P s x.state x.ticks (J.q.reader.count*J.k) := by
  obtain ⟨v,w,setup,_,path,off,_,ticks⟩ := a.execution
  have both := (paid setup rfl).seq ((walk path).seq (leave off))
  rw [ticks]
  simpa only [List.length_replicate,Nat.add_zero,Nat.zero_add] using both

end Spent

/-- Append the later independent seed at the earlier realized stopping
time. The two counts add up to the unsplit record width. -/
theorem Handoff.spent {F u p k B ticks price : ℕ} {yes : Text} {f : Front.Bits B → Row n}
    {μ : PMF (MarkExit n)} {ν : PMF (Final n p k u)}
    (h : Handoff yes P s F n u p k ticks price E f μ ν)
    (hi : 256 < F) (code : At P s.pc (image (full yes) s.pc))
    (shape : ∀ x ∈ μ.support, Shape p k x.state.mem)
    (prior : ∀ x ∈ μ.support, Spent P s x.state x.ticks (B*u))
    (x : Final n p k u) (hx : x ∈ ν.support) :
    Spent P s x.state x.ticks (Front.recordBits B p k*u) := by
  obtain ⟨hy,len,_,_,_,_,_,_,out,r,eq⟩ := h.returns x hx
  have d := h.producer.done x.value.1 hy
  have input : RouteInput (stop F n u) p k u x.value.1.state.mem :=
    ⟨shape _ hy,d.rows.cursor,d.rows.header.count⟩
  have loc : At P x.value.1.state.pc (image routes x.value.1.state.pc) := d.pc ▸ code.second
  have count := routes_count (by unfold stop; omega) input d.live loc
  have last := Spent.fixed_run count (r.call.physical (TapeRAM.tapeLaw_mem x.value.2))
  rw [len,eq,← SplitPaths.bits,Nat.add_comm (Front.recordBits 0 p k * u)]
  exact (prior _ hy).seq last

#print axioms Spent.path
#print axioms Spent.fixed_run
#print axioms Spent.round
#print axioms Spent.batch
#print axioms Handoff.spent

end CVPRelease.ZeroMarks
