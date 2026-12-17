import ExactCVP.ReleaseCacheLeafPlaced

/-! # Passing the calculated chart and reservation to the ordered fresh batch -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramRebase (Represents cache)
open LevelReuse (Cache)
open EndLeaf (Request)
open LeafPorts (Bases job dest fuel time)
open LeafBatch (area Row Route joint)
open CVPRelease.Flow (Segment Exit)

variable {d r m c k j cap price : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {q : Request d r m c} {a : Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    {P : Program} {z w u : State} {W : Window} {t : Text} {E : Finset ℕ}

/-- One stopped exit, retaining the exact continuation of the deterministic
call at tick j. The frame covers all instructions starting at the first PC. -/
structure Result (q : Request d r m c) (a : Bases) (k : ℕ) (P : Program)
    (z w : State) (j cap price : ℕ) (E : Finset ℕ) (x : Exit (List (Row (15*d+r)))) : Prop where
  tail : ∃ y, x = Exit.after j y ∧ LeafPorts.Result q a k P w y
  pc : x.state.pc = w.pc+600
  live : x.state.halted = false
  length : x.value.length = k
  header : LeafBatch.Header (dest q a) k (15*d+r) x.state.mem
  data : WordsAt x.state.mem (dest q a) (x.value.flatMap vw)
  read : LeafBatch.read (15*d+r) x.state.mem = x.value
  count : x.ticks ≤ cap + fuel q a k w.pc
  clock : x.state.time ≤ z.time + (price + time q a k w.pc)
  route : Route P z.pc (w.pc+600) (E ∪ area (job q a k w.pc) 0 k) z x.state x.ticks

/-- Both the mathematical labels and the words read at the physical return
have the full product law. All returned exits are included. -/
structure Production (q : Request d r m c) (a : Bases) (k : ℕ) (P : Program)
    (z w u : State) (j cap price : ℕ) (E : Finset ℕ)
    (μ : PMF (Exit (List (Row (15*d+r))))) : Prop where
  ports : LeafPorts.Execution q a k P w u
  entry : (job q a k w.pc).Input u.mem
  segment : Segment P z (j + fuel q a k w.pc) μ
  labels : μ.map Exit.value = joint q k
  memory : μ.map (fun x => LeafBatch.read (15*d+r) x.state.mem) = joint q k
  flat : μ.map (fun x => LeafBatch.flat x.state.mem) = (joint q k).map (List.flatMap vw)
  exits : ∀ x ∈ μ.support, Result q a k P z w j cap price E x

theorem extend (pre : PickRow.Charged W P t z w j cap price E)
    {x : Exit (List (Row (15*d+r)))} (rlt : LeafPorts.Result q a k P w x) :
    Result q a k P z w j cap price E (Exit.after j x) := by
  have lower : z.pc ≤ w.pc := pre.pc.ge.trans' (Nat.le_add_right ..)
  refine ⟨⟨x, rfl, rlt⟩, rlt.pc, rlt.live, rlt.length, rlt.header, rlt.data,
    rlt.header.read rlt.length rlt.data, Nat.add_le_add pre.count rlt.steps, ?_, ?_⟩
  · rw [← Nat.add_assoc]
    exact rlt.clock.trans (Nat.add_le_add_right pre.cost _)
  · exact ((Route.charged pre).mono le_rfl (Nat.le_add_right ..) Finset.subset_union_left).seq
      (rlt.route.mono lower le_rfl Finset.subset_union_right)

/-- The only stochastic operation here is the original producer. Prepending
a paid call preserves the two ordered-list marginals and the stopping rule. -/
theorem link (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (b : LeafPorts.Layout q a) (pre : PickRow.Charged W P t z w j cap price E)
    (h : LeafPorts.Input q a k w.mem) (code : At P w.pc (LeafPorts.combinedImage w.pc)) :
    ∃ u μ, Production q a k P z w u j cap price E μ := by
  obtain ⟨u, ν, ports, batch, seg, law, mem, outcomes⟩ :=
    LeafPorts.producer full hq hn b h pre.live code
  refine ⟨u, _, ports, ports.ready, seg.prepend pre.returned, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact law
  · rw [PMF.map_comp]
    exact mem
  · rw [PMF.map_comp, PMF.map_comp]
    exact (batch.law (b.batch k w.pc)).2
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact extend pre (outcomes y hy)

variable (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (hq : 0 < q.Q) (hn : 0 < q.nOrig)
include rep full hq hn

/-- Replacement for the 712-instruction entry with the same program image.
The cost of the scan uses the actual integer fields at the supplied scale. -/
theorem cache_producer (b : LeafPorts.Layout q a) (apart : LeafPorts.Apart q a)
    (sep : VarianceRAM.Separate v c) (h : CacheInput (cache D X y) q a k v z.mem)
    (live : z.halted = false) (code : At P z.pc (LeafPorts.cacheImage z.pc)) :
    let C := cache D X y
    let W := cacheWindow C q v
    ∃ w j u μ, Scan C q a k v W P z w j ∧
      w.pc = z.pc+112 ∧ w.mem 254 = (LeafPorts.stride q : ℤ) ∧ u.pc = z.pc+147 ∧
      Production q a k P z w u j (cacheTicks C q) (W.unit (z.pc+112) * cacheTicks C q)
        (LeafPorts.cacheWrites a.qs c) μ ∧
      ∀ x ∈ μ.support, x.state.pc = z.pc+712 := by
  intro C W
  obtain ⟨w, j, first⟩ := cache_placed rep full b apart sep h (W := W) le_rfl le_rfl live code.first
  have pc : w.pc = z.pc+112 := first.paid.pc
  have rest : At P w.pc (LeafPorts.combinedImage w.pc) := by rw [pc]; exact code.second
  obtain ⟨u, μ, prod⟩ := link full hq hn b first.paid first.ready.ports rest
  exact ⟨w, j, u, μ, first, pc, first.ready.scan.stride, by rw [prod.ports.call.exit_pc, pc],
    prod, fun x hx => (prod.exits x hx).pc.trans (by rw [pc])⟩

/-- Integer cache to fresh ordered list in one placed image. -/
theorem producer (b : Layout q a s v) (h : Input (cache D X y) q a k s v z.mem)
    (live : z.halted = false) (code : At P z.pc (image z.pc)) :
    let C := cache D X y
    ∃ w j u μ, Execution C q a k s v P z w j ∧
      w.pc = z.pc+243 ∧ w.mem 254 = (LeafPorts.stride q : ℤ) ∧ u.pc = z.pc+278 ∧
      Production q a k P z w u j (ticks C q) (fee C q s v z.pc) (writes q a s) μ ∧
      ∀ x ∈ μ.support, x.state.pc = z.pc+843 := by
  intro C
  obtain ⟨w, j, first⟩ := placed rep full b h live code.first
  have pc : w.pc = z.pc+243 := first.paid.pc
  have rest : At P w.pc (LeafPorts.combinedImage w.pc) := by rw [pc]; exact code.second
  obtain ⟨u, μ, prod⟩ := link full hq hn b.ports first.paid first.ready.ports rest
  exact ⟨w, j, u, μ, first, pc, first.ready.scan.stride, by rw [prod.ports.call.exit_pc, pc],
    prod, fun x hx => (prod.exits x hx).pc.trans (by rw [pc])⟩

#print axioms extend
#print axioms link
#print axioms cache_producer
#print axioms producer

end CVPRelease.CacheLeaf
