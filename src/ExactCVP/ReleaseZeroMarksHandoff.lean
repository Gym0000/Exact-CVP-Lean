import ExactCVP.ReleaseZeroMarksCall

/-! # Unconditional continuation, including for zero-width marks

The product retains the entire earlier exit. The path and row arrays
can instead be observed from the final memory alone.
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

open Front (Bits recordBits readList readRecord)
open CVP.PairStream (Record)
open TapeRAM (tapeLaw)

variable {C F n u p k B ticks price : ℕ} {m v : Memory} {s : State} {P : Program}
    {t : Seed p k u} {yes : Text} {E : Finset ℕ}
    {f : Bits B → Row n} {xs : List (Row n)}

/-- Read the actual count and path base. The row read uses the independent
rank and row base in the producer's header. -/
def readPaths (m : Memory) : List ℕ :=
  List.ofFn fun i : Fin (m 100).toNat => (m ((m 205).toNat+i.val)).toNat

def observe (n : ℕ) (m : Memory) : List (ℕ × Row n) :=
  (readPaths m).zip (LeafBatch.read n m)

theorem Routed.read (a : Routed C p k u t m) (count : m 100 = (u : ℤ)) :
    readPaths m = SplitPaths.paths p k u t := by
  let ps := SplitPaths.paths p k u t
  have data : WordsAt m (pathAddr C p k u) (ps.map Nat.cast) := by
    simpa only [ps,SplitPaths.paths,List.map_map,Function.comp_def] using a.decoded.paths
  have len : ps.length = u := paths_length t
  simp only [readPaths,count,a.args.paths,Int.toNat_natCast,← len]
  refine Eq.trans ?_ (List.ofFn_get ps)
  apply congrArg List.ofFn
  funext l
  change (m (pathAddr C p k ps.length + l.val)).toNat = _
  rw [congrArg (pathAddr C p k) len]
  rw [wordsAt_get data l.val (by rw [List.length_map]; exact l.isLt),List.getElem_map,
    Int.toNat_natCast]
  rfl

structure Stored (F n u p k : ℕ) (xs : List (Row n)) (t : Seed p k u)
    (m : Memory) : Prop where
  header : Header F u n m
  cursor : m 219 = (stop F n u : ℤ)
  length : xs.length = u
  data : WordsAt m F (xs.flatMap vw)
  routes : Routed (stop F n u) p k u t m
  clean : Clean (free (stop F n u) p k u) m

theorem retained (hi : 256 < F) (a : Rows F n u xs m)
    (fr : SameOutside (routeSet (stop F n u) p k u) m v) :
    Header F u n v ∧ v 219 = (stop F n u : ℤ) ∧ WordsAt v F (xs.flatMap vw) ∧
      Clean (free (stop F n u) p k u) v := by
  have top : 256 < stop F n u := by unfold stop; omega
  refine ⟨⟨(fr 100 (route_out top (by omega))).trans a.header.count,
    (fr 102 (route_out top (by omega))).trans a.header.ptr,
    (fr 248 (route_out top (by omega))).trans a.header.rank⟩,
    (fr 219 (route_out top (by omega))).trans a.cursor,?_,?_⟩
  · intro l
    have lt := l.isLt
    simp only [PickRow.flat_length,a.length] at lt
    exact (fr _ (route_out top (by unfold stop; omega))).trans (a.data l)
  · intro l h
    have b : stop F n u ≤ l := by
      unfold free auxAddr pathAddr seedAddr at h
      omega
    exact (fr l (route_out top (by omega))).trans (a.clean l b)

theorem Stored.read (a : Stored F n u p k xs t m) :
    observe n m = (SplitPaths.paths p k u t).zip xs := by
  rw [observe,a.routes.read a.header.count,a.header.read a.length a.data]

theorem Stored.multiplicity (a : Stored F n u p k xs t m) :
    (observe n m).length = u ∧ (observe n m).map Prod.snd = xs ∧
      (observe n m).map Prod.fst = SplitPaths.paths p k u t ∧
      ∀ x : Row n, ((observe n m).map Prod.snd).count x = xs.count x := by
  rw [a.read]
  have len := paths_length t
  have h := a.length
  have snd : ((SplitPaths.paths p k u t).zip xs).map Prod.snd = xs := by
    simp [List.map_snd_zip,len,h]
  rw [snd]
  simp [List.map_fst_zip,len,h]

abbrev MarkExit (n : ℕ) := Exit (List (Row n))
abbrev Final (n p k u : ℕ) := Exit (MarkExit n × Seed p k u)

def records (y : Final n p k u) : List (Record (Nat.pow 2 p) (Row n)) :=
  List.zipWith SplitPaths.put y.value.1.value (SplitPaths.routes p k u y.value.2)

/-- The clock, old label, old state, and even the duration of the entire
producer are independent of the later seed. -/
structure Handoff (yes : Text) (P : Program) (s : State) (F n u p k ticks price : ℕ)
    (E : Finset ℕ) (f : Bits B → Row n) (μ : PMF (MarkExit n))
    (ν : PMF (Final n p k u)) : Prop where
  producer : Produced (gate yes) P s F n u ticks price E f μ
  segment : Segment P s (ticks+routeTicks p k u) ν
  independent : ν.map Exit.value =
    μ.bind (fun x => (tapeLaw (recordBits 0 p k*u)).map (Prod.mk x))
  returns : ∀ y ∈ ν.support,
    y.value.1 ∈ μ.support ∧ y.ticks = y.value.1.ticks + routeTicks p k u ∧
    y.state.pc = s.pc+(lowered (full yes)).size ∧ y.state.halted = false ∧
    Stored F n u p k y.value.1.value y.value.2 y.state.mem ∧
    SameOutside (E ∪ routeSet (stop F n u) p k u) s.mem y.state.mem ∧
    y.state.time ≤ s.time + (price+routeCost (stop F n u) p k u P.length) ∧
    LeafBatch.Route P s.pc y.state.pc (E ∪ routeSet (stop F n u) p k u) s y.state y.ticks ∧
    ∃ out, RouteCall (stop F n u) p k u P y.value.1.state out ∧ y.state = out y.value.2

variable {μ : PMF (MarkExit n)} {ν : PMF (Final n p k u)}

/-- There is no branch on the number, width, or values of the marks
between this producer and the first instruction of the route batch. -/
theorem handoff (hi : 256 < F) (a : Produced (gate yes) P s F n u ticks price E f μ)
    (shape : ∀ x ∈ μ.support, Shape p k x.state.mem)
    (code : At P s.pc (image (full yes) s.pc)) :
    ∃ ν, Handoff yes P s F n u p k ticks price E f μ ν := by
  let C := stop F n u
  have high : 256 < C := by unfold C stop; omega
  have entry (x) (hx : x ∈ μ.support) : RouteInput C p k u x.state.mem :=
    ⟨shape x hx,(a.done x hx).rows.cursor,(a.done x hx).rows.header.count⟩
  have place (x) (hx : x ∈ μ.support) : At P x.state.pc (image routes x.state.pc) :=
    (a.done x hx).pc ▸ code.second
  obtain ⟨out,h⟩ := Adaptive.select_on μ (fun x out => RouteCall C p k u P x.state out)
    (fun x hx => routes_placed high (entry x hx) (a.done x hx).live (place x hx))
  refine ⟨TapeRAM.fresh μ (tapeLaw (recordBits 0 p k*u)) out (routeTicks p k u),a,
    TapeRAM.fresh_segment a.segment (fun x hx => (h x hx).call.law),
    TapeRAM.fresh_joint ..,?_⟩
  intro y hy
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have call := h x hx
  have d := a.done x hx
  have fr := call.frame b
  obtain ⟨header,cursor,data,clean⟩ := retained hi d.rows fr
  have pc := call.call.pc b
  have post := call.route b high (entry x hx) d.live (place x hx)
  have old := d.route.mono le_rfl (show x.state.pc ≤ (out x b).pc by omega)
    (Finset.subset_union_left (s₂ := routeSet C p k u))
  have before : s.pc ≤ x.state.pc := by rw [d.pc]; omega
  refine ⟨hx,rfl,?_,call.call.live b,⟨header,cursor,d.rows.length,data,call.result b,clean⟩,
    d.frame.union_trans fr,?_,old.seq (post.mono before le_rfl Finset.subset_union_right),
    out x,call,rfl⟩
  · change (out x b).pc = _
    rw [pc,d.pc,gate_size,full_size,Nat.add_assoc]
  · change (out x b).time ≤ s.time + (price+routeCost C p k u P.length)
    have := d.time
    have := call.time b
    omega

namespace Handoff

variable (h : Handoff yes P s F n u p k ticks price E f μ ν)
include h

theorem law :
    ν.map records =
      (CVP.Poisson.uniform (Bits (recordBits B p k*u))).map (readList (readRecord p f k) u) := by
  let pair := fun x : MarkExit n × Seed p k u =>
    List.zipWith SplitPaths.put x.1.value (SplitPaths.routes p k u x.2)
  change ν.map (pair ∘ Exit.value) = _
  rw [← PMF.map_comp,h.independent,PMF.map_bind,SplitPaths.record_law,← marks,← h.producer.law,
    PMF.bind_map]
  apply CVPRelease.Flow.bind_on
  intro x _
  simp only [SplitPaths.routeLaw,PMF.map_comp,Function.comp_apply,tape_uniform]
  rfl

theorem memory :
    ν.map (fun y => observe n y.state.mem) =
      (CVP.Poisson.uniform (Bits (recordBits B p k*u))).map
        (fun bits => (readList (readRecord p f k) u bits).map RouteLayer.pack) := by
  have eq : ν.map (fun y => observe n y.state.mem) =
      (ν.map records).map (List.map RouteLayer.pack) := by
    rw [PMF.map_comp]
    apply LeafBatch.map_on
    intro y hy
    have stored := (h.returns y hy).2.2.2.2.1
    rw [stored.read,Function.comp_apply,records,SplitPaths.ordered]
    rfl
  rw [eq,h.law,PMF.map_comp]
  rfl

theorem after_empty (zero : marks f u = PMF.pure (zeros n u)) :
    ν.map records = (SplitPaths.routeLaw p k u).map (List.zipWith SplitPaths.put (zeros n u)) :=
  h.law.trans (route_after_empty f zero p k)

theorem all_paths (y : Final n p k u) (hy : y ∈ ν.support) :
    (records y).length = u ∧
    (observe n y.state.mem).length = u ∧
    (observe n y.state.mem).map Prod.snd = y.value.1.value ∧
    (observe n y.state.mem).map Prod.fst = SplitPaths.paths p k u y.value.2 ∧
    ∀ x : Row n, ((observe n y.state.mem).map Prod.snd).count x = y.value.1.value.count x := by
  have a := (h.returns y hy).2.2.2.2.1
  exact ⟨(ordered y.value.2 a.length).1,a.multiplicity⟩

end Handoff

#print axioms readPaths
#print axioms observe
#print axioms records
#print axioms Stored.multiplicity
#print axioms handoff
#print axioms Handoff.law
#print axioms Handoff.memory
#print axioms Handoff.all_paths

end CVPRelease.ZeroMarks
