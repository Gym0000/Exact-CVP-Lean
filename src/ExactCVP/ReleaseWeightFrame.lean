import ExactCVP.ReleaseWindowTable
import ExactCVP.ReleaseWeightJoin
import ExactCVP.ReleaseLeafPorts
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseWeightFrameCuts

/-!
# Paid return of the shared weight table

The fixed 466-instruction image saves the two ranks and the cut, tests the
resident count and returns live on both paths. The positive arm contains
the unmodified WindowTable.joined image at offset 10 followed by four
additions at offset 462. The empty arm takes ten steps in all and uses
the incoming free address for both empty arrays.

Entry is WindowTable.Input, equivalently the flat fields in input_iff.
At return 150 through 154 contain count, sums base, records base, current
rank and original rank. The cut is in 156 and the exclusive frontier in
113. The program leaves 155, 157 and 158 to later chart preparation.
It uses neither a random instruction nor a call to the leaf producer.

* release packages the returning execution, prefix frame, capacity, exact
  price trace and polynomial fee. The signed quotient need only be positive
  when there are children. empty_placed drops all unused array premises.
* reader_release constructs the actual shared arrays for every matrix on
  one run. for_request specializes to a supplied EndLeaf request. at_call
  fixes the cut, index and depth to those of the recursive forest.
* Execution.breakpoint and Visit.publication expose the internal call and
  the four exports. Execution.dispatch covers a following caller count test.
* Frame.spine, Frame.cache and Reader.reuse transport resident data across
  later preparations. Execution.clean_iff gives the exact frontier.

Build the ReleaseWeightFrame suffixes in dependency order Code, Joined,
Blocks, Retain, Runs, Cost, Preserve, Reader, Placed, Break, Forest, End,
Boundary, Cuts, then this entry.
-/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP.BinaryFiber (Maps)
open WindowTable (combinedWindow)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}
variable {P : Program} {s z b : State} {j i : ℕ}

/-- The same physical return witnesses the composition contract, all
persistent words, both source arrays, every prefix and the continuation.
No charge depends on old scratch contents, incoming time or incoming peak. -/
theorem release (layout : Layout a c f m l k xs.length)
    (input : Input a c f X y D k xs n s.mem) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ l)
    (hq : 0 < xs.length → 0 < variance s.mem) (live : s.halted = false)
    (site : At P s.pc (program s.pc)) :
    let N := xs.length
    let E := writes f m l k N
    let W := combinedWindow f X y D k xs n s.mem
    let B := rawBits s.mem
    let H := WindowTable.joinedWidth m l n N.size (ScaledWeights.basisBits X y)
      (bits D) (WeightJoin.tableBits xs.get) B
    let cost := (N+1)*feePoly f.size m l n N.size (ScaledWeights.basisBits X y)
      (bits D) (WeightJoin.tableBits xs.get) B s.pc.size
    ∃ z j, Execution P s z j f X y D k xs n ∧
      Runs W text s.mem (ticks m l k N n B) E
        (fun u => u = z.mem ∧ Result f X y D k xs (variance s.mem) n u) ∧
      Steps W text s.mem z.mem j ∧ PrefixIn text s.mem j E ∧
      SameOutside E s.mem z.mem ∧ WritePrefix P s j E ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+466 ∧ z.halted = false ∧
      z.mem 150 = ↑N ∧ z.mem 151 = ↑(sumBase f m l k N) ∧
      z.mem 152 = ↑(records f m l k N) ∧ z.mem 153 = ↑l ∧ z.mem 154 = ↑n ∧
      z.mem 156 = ↑k ∧ z.mem 113 = ↑(frontier f m l k N) ∧
      (z.mem 113).toNat = (z.mem 151).toNat + N ∧
      (z.mem 113).toNat ≤ f + (2*(l+1)*m + N*(l+5)) ∧ E.card = 77 + allocation m l k N ∧
      (Guest.Clean f s.mem → Guest.Clean (z.mem 113).toNat z.mem) ∧
      (∀ i ≤ j, ∀ b ∈ (run P i s).support, Frame f m l k N s.mem b.mem ∧
        GramRAM.Packed b.mem a X y ∧ Edge.TableAt b.mem c xs.get ∧
        (Guest.Clean f s.mem → Guest.Clean (frontier f m l k N) b.mem)) ∧
      (∀ i < j, ∀ b ∈ (run P i s).support, s.pc ≤ b.pc ∧ b.pc < z.pc) ∧
      (N = 0 → j = 10 ∧ z.mem 150 = 0 ∧ z.mem 113 = ↑f ∧ PrefixIn text s.mem 10 emptyWrites) ∧
      (∀ ne : 0 < N, Built f X y D k xs ne (variance s.mem) n z.mem ∧
        z.mem ((z.mem 113).toNat-1) = z.mem 25 ∧ 0 < z.mem 25 ∧
        ∃ start mid i, Visit P s start mid z j i f X y D k xs ne n) ∧
      j ≤ (N+1)*stepPoly m l n N.size B ∧
      PrefixBounds P s j (limit (next f m l k N) N + l) (H + addr f.size m l N.size s.pc.size + 2) ∧
      TapeRAM.PrefixSafe P s j cost E ∧
      (∃ states ops, GaussRAM.PriceTrace P s z j states ops ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
      z.time ≤ s.time + cost ∧ z.peak ≤ max s.peak (space s.mem + 2*cost) ∧
      ∀ extra, run P (j+extra) s = run P extra z := by
  intro N E W B H cost
  obtain ⟨z,j,out,hosts⟩ := placed layout input rep full hk hq live
  have x := hosts P site
  have h := x.paid
  have p := out.ports
  obtain ⟨_,cap,card,_⟩ := x.capacity
  refine ⟨z,j,x,x.runs,h.steps,h.written,h.frame,h.stores,h.returned,h.pc,h.live,
    p.count,p.cumulative,p.table,p.rank,p.original,p.cut,p.free,?_,cap,card,x.tail,?_,
    fun _ hi _ hb => EndLeaf.first_return h hi hb,?_,?_,h.count.trans (ticks_le m n N B hk),
    x.words,EndLeaf.prefix_safe h,h.trace,h.cost,h.peak,h.resume⟩
  · rw [p.free,p.cumulative,Int.toNat_natCast,Int.toNat_natCast]
    exact (capacity f m l k N).2.2.1.symm
  · intro i hi b hb
    obtain ⟨fr,tail,_⟩ := x.during hi hb
    obtain ⟨cols,children⟩ := fr.sources layout input
    exact ⟨fr,cols,children,tail⟩
  · intro zero
    obtain ⟨time,_,cnt,_,_,free,pre,_⟩ := x.empty zero
    exact ⟨time,cnt,free,pre⟩
  · intro ne
    obtain ⟨last,pos⟩ := out.last ne (hq ne)
    exact ⟨out.built ne,last,pos,x.breakpoint ne⟩

section ReaderEntry
variable {d r : ℕ} {U : Data m (15*d+r)} {A' : Basis m (15*d+r)}
    {zs : List (Coeff (15*d+r-k))} {q : EndLeaf.Request d r m k}

/-- An exact request, including its actual original rank and level. No
separate precision, chart, matrix image or cumulative array is supplied. -/
theorem for_request (layout : Layout a c f m (15*d+r) k q.xs.length)
    (input : Input a c f U y D k q.xs q.nOrig s.mem)
    (rep : GramRebase.Represents U y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (hp : 0 < q.Q) (level : variance s.mem = Pick.qSq q.Q q.nOrig q.i)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    ∃ z j, Execution P s z j f U y D k q.xs q.nOrig ∧
      Reader f U y D q z.mem ∧ run P j s = PMF.pure z ∧ z.pc = s.pc+466 ∧
      z.halted = false ∧ z.time ≤ s.time + fee f U y D k q.xs q.nOrig s ∧
      (Guest.Clean f s.mem → Guest.Clean (z.mem 113).toNat z.mem) ∧
      (∀ rows qs mat free, ScaledWeights.Handoff q
        (LeafPorts.bases q (bases z.mem rows qs mat free)) z.mem) ∧
      WordsAt z.mem (z.mem 151).toNat (LeafPorts.cumulative q) ∧
      WordsAt z.mem (z.mem 152).toNat (q.xs.flatMap vw) ∧
      ∀ extra, run P (j+extra) s = run P extra z := by
  have pos : 0 < variance s.mem := level.symm ▸ ForestCost.variance_pos hp _ _
  obtain ⟨z,j,out,hosts⟩ := placed layout input rep full q.hk (fun _ => pos) live
  have x := hosts P site
  have reader := out.reader (q := q) rep full hp level
  exact ⟨z,j,x,reader,x.paid.returned,x.paid.pc,x.paid.live,x.paid.cost,x.tail,
    reader.handoff,reader.arrays.cumulative,reader.arrays.children,x.paid.resume⟩

/-- A single physical run for every matrix and depth. The only variance
condition is on the quotient of the two actual signed input words and
only on the nonempty path. No positive request occurs in the empty case. -/
theorem reader_release (layout : Layout a c f m (15*d+r) k zs.length)
    (input : Input a c f U y D k zs n s.mem)
    (rep : GramRebase.Represents U y D A' t) (full : LinearIndependent ℚ A'.col)
    (hk : k ≤ 15*d+r) (level : 0 < zs.length → 0 < Q ∧ variance s.mem = Pick.qSq Q n i)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    let N := zs.length
    let W := combinedWindow f U y D k zs n s.mem
    let E := writes f m (15*d+r) k N
    ∃ z j, Execution P s z j f U y D k zs n ∧
      Runs W text s.mem (ticks m (15*d+r) k N n (rawBits s.mem)) E
        (fun u => u = z.mem ∧ Result f U y D k zs (variance s.mem) n u) ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+466 ∧ z.halted = false ∧
      Frame f m (15*d+r) k N s.mem z.mem ∧ Ports f m (15*d+r) k N n z.mem ∧
      (N = 0 → j = 10 ∧ z.mem 150 = 0 ∧ z.mem 113 = ↑f) ∧
      (∀ ne : 0 < N, ∀ J (M : Maps (15*d) r),
        let q := request A' hk t Q n i J zs ne M
        Reader f U y D q z.mem ∧ Arrays f U y D q z.mem ∧
        WordsAt z.mem (z.mem 151).toNat (LeafPorts.cumulative q) ∧
        WordsAt z.mem (z.mem 152).toNat (zs.flatMap vw) ∧
        ∀ rows qs mat free, ScaledWeights.Handoff q
          (LeafPorts.bases q (bases z.mem rows qs mat free)) z.mem) ∧
      (Guest.Clean f s.mem → Guest.Clean (z.mem 113).toNat z.mem) ∧
      z.time ≤ s.time + fee f U y D k zs n s ∧
      ∀ extra, run P (j+extra) s = run P extra z := by
  intro N W E
  have pos (ne : 0 < N) : 0 < variance s.mem := by
    obtain ⟨hp,eq⟩ := level ne
    exact eq.symm ▸ ForestCost.variance_pos hp _ _
  obtain ⟨z,j,out,hosts⟩ := placed layout input rep full hk pos live
  have x := hosts P site
  refine ⟨z,j,x,x.runs,x.paid.returned,x.paid.pc,x.paid.live,x.frame,out.ports,
    ?_,?_,x.tail,x.paid.cost,x.paid.resume⟩
  · intro zero
    obtain ⟨time,_,cnt,_,_,free,_⟩ := x.empty zero
    exact ⟨time,cnt,free⟩
  · intro ne J M q
    obtain ⟨hp,eq⟩ := level ne
    have reader := out.every_matrix rep full hk ne hp eq J M
    exact ⟨reader,reader.arrays,reader.arrays.cumulative,reader.arrays.children,reader.handoff⟩

end ReaderEntry

#print axioms WindowTable.joined
#print axioms saveOps
#print axioms emptyOps
#print axioms publishOps
#print axioms positive
#print axioms branch
#print axioms text
#print axioms program
#print axioms size
#print axioms clean
#print axioms inside
#print axioms scalar_prefix
#print axioms joined_runs
#print axioms after_join
#print axioms input_iff
#print axioms empty_path
#print axioms path
#print axioms of_input
#print axioms runs
#print axioms capacity
#print axioms writes_card
#print axioms fee_le
#print axioms pointer_fee
#print axioms forest_fee
#print axioms Frame.spine
#print axioms Frame.cache
#print axioms placed
#print axioms Execution.breakpoint
#print axioms Visit.publication
#print axioms Execution.during
#print axioms Execution.regions
#print axioms Execution.clean_iff
#print axioms Execution.dispatch
#print axioms empty_placed
#print axioms Result.forest
#print axioms Result.every_matrix
#print axioms Reader.cells
#print axioms Reader.mass
#print axioms Reader.reuse
#print axioms recursive
#print axioms at_call
#print axioms release
#print axioms for_request
#print axioms reader_release
#print axioms Boundary.host
#print axioms Boundary.dirty_execution
#print axioms Boundary.empty_execution
#print axioms Boundary.zero_cut
#print axioms Boundary.full_cut
#print axioms Boundary.singleton

end CVPRelease.WeightFrame
