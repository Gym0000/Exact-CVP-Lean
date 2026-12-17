import ExactCVP.ReleaseZeroMarksMeter

/-! # Joining the real fresh-leaf program to the empty path

The descriptor layout and every fact about the nonempty request occur
under the positive child-count hypothesis. The child count is the length
of the very list used by the mathematical sampler.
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
open GDD.Prob (iidList)

variable {p k u F n B d r D c : ℕ} {P : Program} {s z : State}
    {yes : Text} {m : Memory} {f : Bits B → Row n}

/-- Fixed program for callers with the positive descriptors already ready. -/
def text := gate LeafBatch.text
def fullText := full LeafBatch.text

theorem text_size : (lowered text).size = 574 := rfl
theorem fullText_size : (lowered fullText).size = 649 := rfl

/-- Cost and permitted writes for the selected producer only. -/
structure Budget where
  ticks : ℕ
  price : ℕ
  writes : Finset ℕ

namespace Source

variable (q : Source d r D c) (a : PickRow.Bases) (matrix F u H Y pc : ℕ)

def job (pos : 0 < q.N) : LeafBatch.Job d r D c :=
  ⟨q.request pos,a,matrix,F,u,H,Y,pc+9⟩

def ready (m : Memory) : Prop :=
  ∀ pos : 0 < q.N, let J := q.job a matrix F u H Y pc pos
    J.Valid ∧ J.Input m

def budget : Budget :=
  if pos : 0 < q.N then
    let J := q.job a matrix F u H Y pc pos
    ⟨1+J.ticks,testCost pc q.N+J.time,LeafBatch.area J 0 J.k⟩
  else ⟨9,emptyCost LeafBatch.text pc F (15*d+r) u,emptySet⟩

theorem budget_empty (h : q.N = 0) :
    q.budget a matrix F u H Y pc =
      ⟨9,emptyCost LeafBatch.text pc F (15*d+r) u,emptySet⟩ := by
  rw [budget,dite_eq_right (by omega : ¬0 < q.N)]

theorem shape_kept (shape : Shape p k m) (hi : 256 < F)
    (ready : q.ready a matrix F u H Y pc m) {v : Memory}
    (fr : SameOutside (q.budget a matrix F u H Y pc).writes m v) : Shape p k v := by
  have low (i) (b : i < 20) : v i = m i := by
    apply fr
    rw [budget]
    split
    · rename_i pos
      let J := q.job a matrix F u H Y pc pos
      have lay : J.Layout := (ready pos).1.layout
      have := lay.first.reader.srcHigh
      have := lay.first.reader.vecHigh
      change i ∉ LeafBatch.area J 0 J.k
      simp only [LeafBatch.area,J.ptr_zero,Finset.mem_union,mem_rg]
      have dst : J.dst = F := rfl
      omega
    · change i ∉ emptySet
      simp only [emptySet,registers,Finset.mem_insert,Finset.mem_singleton]
      omega
  exact ⟨(low 18 (by decide)).trans shape.group,(low 19 (by decide)).trans shape.depth⟩

/-- This entry takes no route parameters. The caller obtains a live
return and can use the ordinary row reader at the join PC. -/
theorem placed (hi : 256 < F) (args : Input q.N F (15*d+r) u s.mem) (fresh : Clean F s.mem)
    (ok : q.ready a matrix F u H Y s.pc s.mem) (live : s.halted = false)
    (code : At P s.pc (image text s.pc)) :
    let b := q.budget a matrix F u H Y s.pc
    ∃ μ, Produced text P s F (15*d+r) u b.ticks b.price b.writes q.sample μ ∧
      (∀ x ∈ μ.support, Spent P s x.state x.ticks (q.reader.count*u)) ∧
      (q.N = 0 → ∃ z, Empty LeafBatch.text P s z F (15*d+r) u ∧
        μ = PMF.pure (Exit.mk (zeros (15*d+r) u) z 9)) := by
  intro b
  by_cases pos : 0 < q.N
  · let J := q.job a matrix F u H Y s.pc pos
    have valid : J.Valid := (ok pos).1
    have input : J.Input s.mem := (ok pos).2
    have clean : Clean J.stop s.mem := by
      intro l h
      exact fresh l ((show F ≤ J.stop from Nat.le_add_right ..).trans h)
    obtain ⟨x,one,same,on,site,time,placed⟩ :=
      positive_entry (yes := LeafBatch.text) args pos live code
    have start : x.pc = J.pc := site
    obtain ⟨μ,batch,_⟩ := LeafBatch.producer valid (same.symm ▸ input) start on placed
    have body := from_batch valid (same.symm ▸ clean) start batch
    have h := body.after_test live code one same on site time
    unfold b budget
    rw [dite_eq_left pos]
    refine ⟨_,h,?_,fun bad => False.elim (by omega)⟩
    intro y hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have test := Spent.jump (first (yes := LeafBatch.text) code) one
    have total := test.seq (Spent.batch (batch.path w hw))
    rw [Nat.zero_add] at total
    exact total
  · have zero : q.N = 0 := by omega
    have x : Input 0 F (15*d+r) u s.mem := zero ▸ args
    obtain ⟨z,e⟩ := empty_placed (yes := LeafBatch.text) hi x fresh live code
    unfold b
    rw [q.budget_empty a matrix F u H Y s.pc zero]
    refine ⟨_,e.produced (q.law zero u),?_,fun _ => ⟨z,e,rfl⟩⟩
    intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    rw [(q.empty zero).1,Nat.zero_mul]
    exact Spent.pure_run e.count e.returned

/-- The route dimensions in 18 and 19 survive both sides of the join.
No code or hypothesis selecting routing depends on the mark values. -/
theorem placed_full (hi : 256 < F) (args : Input q.N F (15*d+r) u s.mem) (fresh : Clean F s.mem)
    (ok : q.ready a matrix F u H Y s.pc s.mem) (shape : Shape p k s.mem)
    (live : s.halted = false) (code : At P s.pc (image fullText s.pc)) :
    let b := q.budget a matrix F u H Y s.pc
    ∃ μ ν, Handoff LeafBatch.text P s F (15*d+r) u p k b.ticks b.price b.writes q.sample μ ν ∧
      (∀ x ∈ μ.support, Spent P s x.state x.ticks (q.reader.count*u)) ∧
      (∀ y ∈ ν.support, Spent P s y.state y.ticks (recordBits q.reader.count p k*u)) ∧
      (q.N = 0 → ∃ z, Empty LeafBatch.text P s z F (15*d+r) u ∧
        μ = PMF.pure (Exit.mk (zeros (15*d+r) u) z 9)) := by
  intro b
  obtain ⟨μ,h,spent,e⟩ := q.placed a matrix F u H Y hi args fresh ok live code.first
  have keep (x) (hx : x ∈ μ.support) :=
    q.shape_kept a matrix F u H Y s.pc shape hi ok (h.done x hx).frame
  obtain ⟨ν,done⟩ := handoff (yes := LeafBatch.text) hi h keep code
  exact ⟨μ,ν,done,spent,done.spent hi code keep spent,e⟩

end Source

/-- The memory marginal at the fixed return time, without a state label. -/
theorem Empty.read_law (h : Empty yes P s z F n u) (law : marks f u = PMF.pure (zeros n u)) :
    (run P 9 s).map (fun x => LeafBatch.read n x.mem) =
      iidList ((CVP.Poisson.uniform (Bits B)).map f) u := by
  rw [h.returned,PMF.pure_map,h.output.read]
  exact law.symm

/-- Fixed-length segments may be observed directly by the host after that
many ticks. The conclusion preserves the whole joint state distribution. -/
theorem fixed_state {α : Type} {μ : PMF (Exit α)} {j : ℕ} (a : Segment P s j μ)
    (len : ∀ y ∈ μ.support, y.ticks = j) : run P j s = μ.map Exit.state := by
  rw [a.resume j le_rfl]
  apply CVPRelease.Flow.bind_on
  intro x hx
  rw [len x hx,Nat.sub_self]
  rfl

theorem empty_handoff (hi : 256 < F) (a : Input 0 F n u s.mem) (fresh : Clean F s.mem)
    (law : marks f u = PMF.pure (zeros n u)) (shape : Shape p k s.mem)
    (live : s.halted = false) (code : At P s.pc (image (full yes) s.pc)) :
    ∃ z ν, Empty yes P s z F n u ∧
      Handoff yes P s F n u p k 9 (emptyCost yes s.pc F n u) emptySet f
        (PMF.pure (Exit.mk (zeros n u) z 9)) ν ∧
      run P (9+routeTicks p k u) s = ν.map Exit.state ∧
      ∀ y ∈ ν.support, y.value.1.value = zeros n u ∧ y.ticks = 9+routeTicks p k u := by
  obtain ⟨z,e⟩ := empty_placed (yes := yes) hi a fresh live code.first
  have prod := e.produced law
  have keep (x : MarkExit n) (hx : x ∈ (PMF.pure (Exit.mk (zeros n u) z 9)).support) :
      Shape p k x.state.mem := by
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact (e.routeInput shape).toShape
  obtain ⟨ν,h⟩ := handoff hi prod keep code
  have post (y) (hy : y ∈ ν.support) :
      y.value.1.value = zeros n u ∧ y.ticks = 9+routeTicks p k u := by
    obtain ⟨hx,ticks,_⟩ := h.returns y hy
    have init := (PMF.mem_support_pure_iff ..).mp hx
    rw [init,ticks,init]
    exact ⟨rfl,rfl⟩
  exact ⟨z,ν,e,h,fixed_state h.segment (fun y hy => (post y hy).2),post⟩

/-- Empty-child routing is an actual execution with every arrival intact.
The packed physical marginal equals the unsplit record law. -/
theorem empty_memory (hi : 256 < F) (a : Input 0 F n u s.mem) (fresh : Clean F s.mem)
    (law : marks f u = PMF.pure (zeros n u)) (shape : Shape p k s.mem)
    (live : s.halted = false) (code : At P s.pc (image (full yes) s.pc)) :
    (run P (9+routeTicks p k u) s).map (fun x => observe n x.mem) =
      (CVP.Poisson.uniform (Bits (recordBits B p k*u))).map
        (fun bits => (readList (readRecord p f k) u bits).map RouteLayer.pack) ∧
    ∀ v ∈ (run P (9+routeTicks p k u) s).support,
      v.pc = s.pc+(lowered (full yes)).size ∧ v.halted = false ∧
      (observe n v.mem).length = u ∧ (observe n v.mem).map Prod.snd = zeros n u ∧
      ((observe n v.mem).map Prod.snd).count 0 = u ∧
      ∃ t : Seed p k u, Stored F n u p k (zeros n u) t v.mem ∧
        (observe n v.mem).map Prod.fst = SplitPaths.paths p k u t := by
  obtain ⟨z,ν,_,h,eq,post⟩ := empty_handoff hi a fresh law shape live code
  rw [eq,PMF.map_comp]
  refine ⟨h.memory,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  obtain ⟨_,_,pc,on,stored,_⟩ := h.returns y hy
  rw [(post y hy).1] at stored
  obtain ⟨len,marksEq,pathsEq,_⟩ := stored.multiplicity
  exact ⟨pc,on,len,marksEq,by rw [marksEq,zeros]; simp,y.value.2,stored,pathsEq⟩

#print axioms text
#print axioms fullText
#print axioms Source.placed
#print axioms Source.placed_full
#print axioms Empty.read_law
#print axioms empty_handoff
#print axioms empty_memory

end CVPRelease.ZeroMarks
