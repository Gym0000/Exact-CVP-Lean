import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseSeriesRows
import ExactCVP.ReleaseSplitPaths
import ExactCVP.ReleaseEndLeaf
import ExactCVP.ReleaseFrontEncoding
import ExactCVP.ReleaseZeroMarksTests

/-!
# Returning a batch of marks when the child is empty

* `gate` tests 221 at offset zero. The fallthrough allocates the array
  from clean memory using 225, 227 and 230. It sets the count in 100,
  the base in 102, the rank in 248, and the exclusive end in 219.
  The jump over the positive body is included in the nine charged ticks.
* `empty_batch` is the placed entry with the exact empty series law.
  `empty_runs` is its deterministic library contract. `write_runs` and
  `dirty_placed` implement actual stores when the array can be dirty.
* `join` accepts an arbitrary positive preparation and producer segment.
  `text` uses the resident positive descriptors and `LeafBatch.text`.
  `Source.placed` handles both lengths and returns at offset 574.
* `fullText` follows that join with a fresh route writer and decoder.
  The caller supplies group width and inner depth in 18 and 19.
  The resulting paths begin at the address in 205, and 207 is the
  new clean cursor. `observe` reads the two arrays in arrival order.
  `empty_routes` and `release` prove the packed record law.
* The dependency order after the common stem is Reserve, Write, Gate,
  Law, Join, Routes, Call, Handoff, Coins, Batch, Meter, Series, Tests, then
  this entry.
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

open GDD.Prob (iidList)
open Front (Bits readList readRecord recordBits)

variable {P : Program} {s : State} {yes : Text} {F u p k d r D c : ℕ}

/-- A closed list of all registers read on the empty path, including
intermediates. The only earlier contents required are the four arguments. -/
theorem Empty.sources {z : State} {n : ℕ} (h : Empty yes P s z F n u)
    (code : At P s.pc (image (gate yes) s.pc)) {j : ℕ} (hj : j < 9)
    {v : State} (hv : v ∈ (run P j s).support) :
    ∃ i, P[v.pc]? = some i ∧ TapeRAM.Reads {221,225,227,230,100,101,102,103,248,256} v.mem i := by
  obtain ⟨_,_,_,lo,up⟩ := h.fetch j hj v hv
  obtain ⟨test,body,back,_⟩ := Returning.if_parts code
  rcases show v.pc = s.pc ∨ v.pc = s.pc+1 ∨ v.pc = s.pc+2 ∨ v.pc = s.pc+3 ∨
      v.pc = s.pc+4 ∨ v.pc = s.pc+5 ∨ v.pc = s.pc+6 ∨ v.pc = s.pc+7 ∨ v.pc = s.pc+8
      by omega with eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  · exact ⟨_,test,by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.const 103 1,body 0 (show 0 < 6 by decide),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.mul 100 230 103,body 1 (show 1 < 6 by decide),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.mul 102 227 103,body 2 (show 2 < 6 by decide),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.mul 248 225 103,body 3 (show 3 < 6 by decide),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.mul 101 100 248,body 4 (show 4 < 6 by decide),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.add 219 102 101,body 5 (show 5 < 6 by decide),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.const 256 1,back 0 (by simp),by simp [TapeRAM.Reads,TapeRAM.sources]⟩
  · exact ⟨.jmpPos 256 (s.pc+9+(lowered yes).size),back 1 (by simp),
      by simp [TapeRAM.Reads,TapeRAM.sources]⟩

/-- Outside the two designated reusable scratch arrays on a positive
child, earlier high memory survives the entire producer and route call.
On the empty branch the two exclusions are vacuous. -/
theorem Source.earlier (q : Source d r D c) (bases : PickRow.Bases) (matrix H Y : ℕ)
    {m v : Memory} {pc l : ℕ} (hi : 256 < l) (before : l < F)
    (away : 0 < q.N → l ∉ rg bases.src q.reader.count ∧ l ∉ rg bases.vec (15*d+r))
    (frame : SameOutside ((q.budget bases matrix F u H Y pc).writes ∪
      routeSet (stop F (15*d+r) u) p k u) m v) : v l = m l := by
  apply frame
  rw [Finset.mem_union,not_or]
  constructor
  · rw [Source.budget]
    split
    · rename_i pos
      obtain ⟨tape,tmp⟩ := away pos
      let J := q.job bases matrix F u H Y pc pos
      change l ∉ LeafBatch.area J 0 J.k
      have src : l ∉ rg J.a.src J.q.reader.count := tape
      have vec : l ∉ rg J.a.vec (15*d+r) := tmp
      have dst : J.dst = F := rfl
      simp only [LeafBatch.area,Finset.mem_union,J.ptr_zero,src,vec,or_false,mem_rg,dst]
      omega
    · exact fun h => hi.not_ge (empty_low h)
  · exact route_out (by unfold stop; omega) (by unfold stop; omega)

/-- No placement of descriptors, cumulative array, leaf tape or matrix
is assumed on this path. The equality is a memory marginal of the real
nine transitions, even when there are no row coordinates. -/
theorem empty_batch (A : Spec.Basis D (15*d+r)) (hk : c ≤ 15*d+r) (t : Fin D → ℚ)
    (Q : ℚ) (orig i J : ℕ) (M : Maps (15*d) r)
    (hi : 256 < F) (a : Input 0 F (15*d+r) u s.mem) (fresh : Clean F s.mem)
    (live : s.halted = false) (code : At P s.pc (image (gate yes) s.pc)) :
    let n := 15*d+r
    let reader := SeriesRows.prepare A hk t Q orig i J []
    reader.count = 0 ∧ reader.count*u = 0 ∧ Counts P s 9 0 ∧
    Runs (window F n u) (gate yes) s.mem 9 emptySet (Rows F n u (zeros n u)) ∧
    PrefixIn (gate yes) s.mem 9 emptySet ∧
    (run P 9 s).map (fun x => LeafBatch.read n x.mem) =
      iidList ((CVP.Poisson.uniform (Bits reader.count)).map (reader.read M)) u ∧
    ∃ z, Empty yes P s z F n u ∧ run P 9 s = PMF.pure z ∧
      z.pc = s.pc+9+(lowered yes).size ∧ z.halted = false ∧
      Header F u n z.mem ∧ z.mem 219 = ((F+u*n : ℕ) : ℤ) ∧
      WordsAt z.mem F ((List.replicate u (0 : Row n)).flatMap vw) ∧
      LeafBatch.read n z.mem = List.replicate u 0 ∧ Clean (F+u*n) z.mem ∧
      SameOutside emptySet s.mem z.mem ∧ z.time ≤ s.time + emptyCost yes s.pc F n u ∧
      (∀ j ≤ 9, ∀ y ∈ (run P j s).support, ∀ l, 256 < l → y.mem l = s.mem l) ∧
      ∀ more, run P (9+more) s = run P more z := by
  intro n reader
  obtain ⟨width,total,law⟩ := empty_series A hk t Q orig i J M u
  obtain ⟨z,e⟩ := empty_placed hi a fresh live code
  exact ⟨width,total,e.count,empty_runs yes hi a fresh,e.path.written,e.read_law law.symm,
    z,e,e.returned,by rw [e.path.pc,gate_size,Nat.add_assoc],e.path.live,
    e.output.header,e.output.cursor,e.output.data,e.output.read,e.output.clean,
    e.path.frame,e.time,fun _ hj _ hy => e.high hj hy,
    fun more => by rw [run_add,e.returned,PMF.pure_bind]⟩

/-- Count only actual random instructions. With an empty child every
one of them belongs to routing. In particular, the route depth is not
shortened by the absence of mark bits. -/
theorem empty_routes (A : Spec.Basis D (15*d+r)) (hk : c ≤ 15*d+r) (t : Fin D → ℚ)
    (Q : ℚ) (orig i J : ℕ) (M : Maps (15*d) r)
    (hi : 256 < F) (a : Input 0 F (15*d+r) u s.mem) (fresh : Clean F s.mem)
    (shape : Shape p k s.mem) (live : s.halted = false)
    (code : At P s.pc (image (full yes) s.pc)) :
    let n := 15*d+r
    let reader := SeriesRows.prepare A hk t Q orig i J []
    let steps := 9+routeTicks p k u
    let L := recordBits reader.count p k*u
    L = (k+1)*(p+1)*u ∧ Counts P s steps L ∧
    PrefixIn (full yes) s.mem steps (emptySet ∪ routeSet (stop F n u) p k u) ∧
    (run P steps s).map (fun x => observe n x.mem) =
      (CVP.Poisson.uniform (Bits L)).map
        (fun bits => (readList (readRecord p (reader.read M) k) u bits).map RouteLayer.pack) ∧
    ∀ v ∈ (run P steps s).support,
      v.pc = s.pc+(lowered (full yes)).size ∧ v.halted = false ∧
      (observe n v.mem).length = u ∧ (observe n v.mem).map Prod.snd = zeros n u ∧
      ((observe n v.mem).map Prod.snd).count 0 = u ∧
      ∃ seed : Seed p k u, Stored F n u p k (zeros n u) seed v.mem ∧
        (observe n v.mem).map Prod.fst = SplitPaths.paths p k u seed := by
  intro n reader steps L
  have law := (empty_series A hk t Q orig i J M u).2.2
  have width : L = (k+1)*(p+1)*u := by
    change recordBits 0 p k*u = _
    rw [Front.recordBits_eq,Nat.zero_add]
  exact ⟨width,by rw [width]; exact (empty_full_count hi a fresh shape live code).2,
    empty_full_prefix yes hi a fresh shape,empty_memory hi a fresh law.symm shape live code⟩

/-- Both sides of the concrete join, with a common continuation and one
conditional law given the child list and the shared matrix. The stored
marks and the complete routed records are observations of the same run. -/
theorem release (q : Source d r D c) (bases : PickRow.Bases) (matrix H Y : ℕ)
    (hi : 256 < F) (a : Input q.N F (15*d+r) u s.mem) (fresh : Clean F s.mem)
    (ok : q.ready bases matrix F u H Y s.pc s.mem) (shape : Shape p k s.mem)
    (live : s.halted = false) (code : At P s.pc (image fullText s.pc)) :
    let n := 15*d+r
    let b := q.budget bases matrix F u H Y s.pc
    let law := iidList ((CVP.Poisson.uniform (Bits q.reader.count)).map q.sample) u
    let all := (CVP.Poisson.uniform (Bits (recordBits q.reader.count p k*u))).map
      (readList (readRecord p q.sample k) u)
    recordBits 0 p k*u + q.reader.count*u = recordBits q.reader.count p k*u ∧
    ∃ μ ν, Handoff LeafBatch.text P s F n u p k b.ticks b.price b.writes q.sample μ ν ∧
      Segment P s b.ticks μ ∧ μ.map Exit.value = law ∧
      μ.map (fun x => LeafBatch.read n x.state.mem) = law ∧
      (∀ x ∈ μ.support, Spent P s x.state x.ticks (q.reader.count*u)) ∧
      Segment P s (b.ticks+routeTicks p k u) ν ∧
      (∀ y ∈ ν.support, Spent P s y.state y.ticks (recordBits q.reader.count p k*u)) ∧
      ν.map Exit.value = μ.bind (fun x =>
        (CVP.Poisson.uniform (Seed p k u)).map (Prod.mk x)) ∧
      ν.map records = all ∧
      ν.map (fun x => observe n x.state.mem) = all.map (List.map RouteLayer.pack) ∧
      (∀ y ∈ ν.support, y.state.pc = s.pc+649 ∧ y.state.halted = false ∧
        (observe n y.state.mem).length = u ∧
        (observe n y.state.mem).map Prod.snd = y.value.1.value ∧
        (observe n y.state.mem).map Prod.fst = SplitPaths.paths p k u y.value.2 ∧
        y.state.time ≤ s.time+(b.price+routeCost (stop F n u) p k u P.length)) ∧
      (q.N = 0 → q.reader.count = 0 ∧ Counts P s 9 0 ∧
        Counts P s (9+routeTicks p k u) ((k+1)*(p+1)*u) ∧
        ν.map records =
          (SplitPaths.routeLaw p k u).map (List.zipWith SplitPaths.put (zeros n u))) := by
  intro n b law all
  obtain ⟨μ,ν,h,prior,total,_⟩ := q.placed_full bases matrix F u H Y hi a fresh ok shape live code
  refine ⟨SplitPaths.bits ..,μ,ν,h,h.producer.segment,h.producer.law,h.producer.read,prior,
    h.segment,total,h.independent,h.law,?_,?_,?_⟩
  · rw [h.memory]
    unfold all
    rw [PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨_,_,pc,on,_,_,time,_⟩ := h.returns y hy
    obtain ⟨_,len,rows,paths,_⟩ := h.all_paths y hy
    exact ⟨pc,on,len,rows,paths,time⟩
  · intro eq
    have arg : Input 0 F (15*d+r) u s.mem := eq ▸ a
    have counts := empty_full_count (yes := LeafBatch.text) hi arg fresh shape live code
    exact ⟨(q.empty eq).1,counts.1,counts.2,h.after_empty (q.law eq u)⟩

#print axioms reserveOps
#print axioms reserve
#print axioms wipeOps
#print axioms writeZeros
#print axioms gate
#print axioms seedOps
#print axioms pathOps
#print axioms decode
#print axioms routes
#print axioms full
#print axioms text
#print axioms fullText
#print axioms image
#print axioms testCost
#print axioms emptyCost
#print axioms routeCost
#print axioms Empty.sources
#print axioms Source.earlier
#print axioms Rows.get
#print axioms Produced.flat
#print axioms Source.positive_law
#print axioms writeLog_length
#print axioms empty_batch
#print axioms empty_routes
#print axioms join
#print axioms producer
#print axioms release

end CVPRelease.ZeroMarks
