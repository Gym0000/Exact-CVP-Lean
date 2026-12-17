import ExactCVP.ReleaseCacheLeafTrace

/-! # Keeping all the random tapes, including exhausted attempts -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramRebase (Represents cache)
open EndLeaf (Request Sample)
open LeafPorts (Bases job fuel)
open LeafBatch (Row joint tapeProduct project)
open CVPRelease.Flow (Segment Exit)

variable {d r m c k j cap price : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {q : Request d r m c} {a : Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    {P : Program} {z w u : State} {E : Finset ℕ}

def failures (q : Request d r m c) (ts : List (Sample q)) :=
  ts.map fun t => (q.withTape t).leaf.batch.failure

/-- Retain the chronological physical draw histories. Projecting the
labels changes neither the running time nor the returned state. -/
structure Tapes (q : Request d r m c) (a : Bases) (k : ℕ) (P : Program)
    (z w u : State) (j cap price : ℕ) (E : Finset ℕ)
    (τ : PMF (Exit (List (Sample q)))) : Prop where
  segment : Segment P z (j + fuel q a k w.pc) τ
  fresh : τ.map Exit.value = tapeProduct q k
  history : ∀ x ∈ τ.support, ∃ y, LeafBatch.TapeHistory (job q a k w.pc) P u y ∧
    x = Exit.after j (Exit.after (LeafPorts.ticks (LeafPorts.mass q)) y)
  output : Production q a k P z w u j cap price E (τ.map (project q))

variable {τ : PMF (Exit (List (Sample q)))}

theorem Tapes.outcome (all : Tapes q a k P z w u j cap price E τ)
    {x : Exit (List (Sample q))} (hx : x ∈ τ.support) :
    Result q a k P z w j cap price E (project q x) :=
  all.output.exits _ ((PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩)

/-- This joint law retains the exhaustion pattern along with the physical
records. No conditioning, dropping or reordering of failed draws occurs. -/
theorem Tapes.failure_law (all : Tapes q a k P z w u j cap price E τ) :
    τ.map (fun x => (failures q x.value, LeafBatch.read (15*d+r) x.state.mem)) =
      (tapeProduct q k).map fun ts => (failures q ts, ts.map (q.reader.read q.M)) := by
  rw [← all.fresh, PMF.map_comp]
  apply LeafBatch.map_on
  intro x hx
  exact congrArg (Prod.mk (failures q x.value)) (all.outcome hx).read

theorem Tapes.realize (all : Tapes q a k P z w u j cap price E τ)
    (ts : List (Sample q)) (len : ts.length = k) :
    ∃ x ∈ τ.support, x.value = ts ∧ x.state ∈ (run P x.ticks z).support ∧
      LeafBatch.read (15*d+r) x.state.mem = ts.map (q.reader.read q.M) := by
  have supp := LeafBatch.tapes_supported q ts
  rw [len, ← all.fresh] at supp
  obtain ⟨x, hx, val⟩ := (PMF.mem_support_map_iff ..).mp supp
  exact ⟨x, hx, val, all.segment.physical _ hx, (all.outcome hx).read.trans
    (congrArg (List.map (q.reader.read q.M)) val)⟩

private theorem label_law (fresh : τ.map Exit.value = tapeProduct q k) :
    (τ.map (project q)).map Exit.value = joint q k := by
  rw [← LeafBatch.image_law, ← fresh, PMF.map_comp, PMF.map_comp]
  rfl

/-- A version of the same 843-instruction call retaining the writer tapes.
Each path factors through the actual physical countdown at the batch site. -/
theorem tape_producer (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (b : Layout q a s v) (h : Input (cache D X y) q a k s v z.mem)
    (live : z.halted = false) (code : At P z.pc (image z.pc)) :
    let C := cache D X y
    ∃ w j u τ, Execution C q a k s v P z w j ∧
      Tapes q a k P z w u j (ticks C q) (fee C q s v z.pc) (writes q a s) τ := by
  intro C
  obtain ⟨w, j, pre⟩ := placed rep full b h live code.first
  have site : At P w.pc (LeafPorts.combinedImage w.pc) := by
    rw [pre.paid.pc]
    exact code.second
  obtain ⟨head, body⟩ := LeafPorts.placement site
  obtain ⟨u, ports⟩ := LeafPorts.placed hq b.ports pre.ready.ports pre.paid.live head
  have go : At P u.pc (LeafBatch.image u.pc) := by
    rw [ports.call.exit_pc]
    exact body
  obtain ⟨ν, seg, dist, paths⟩ := LeafBatch.tape_batch (b.ports.valid full hq hn k w.pc)
    ports.ready ports.call.exit_pc ports.call.paid.live go
  let f := LeafPorts.ticks (LeafPorts.mass q)
  let τ := (ν.map (Exit.after f)).map (Exit.after j)
  have physical : Segment P z (j + fuel q a k w.pc) τ :=
    (seg.prepend ports.call.paid.returned).prepend pre.paid.returned
  have fresh : τ.map Exit.value = tapeProduct q k := by
    unfold τ
    rw [PMF.map_comp, PMF.map_comp]
    exact dist
  have labels := label_law (q := q) fresh
  have outputs : ∀ x ∈ (τ.map (project q)).support,
      Result q a k P z w j (ticks C q) (fee C q s v z.pc) (writes q a s) x := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact extend pre.paid (LeafPorts.result ports (paths y hy).output (seg.bounded y hy))
  obtain ⟨mem, flat⟩ := LeafBatch.memory_law (J := job q a k w.pc) labels
    (fun x hx => ⟨(outputs x hx).header, (outputs x hx).length, (outputs x hx).data⟩)
  refine ⟨w, j, u, τ, pre, physical, fresh, ?_, ports, ports.ready,
    physical.map (List.map (q.reader.read q.M)), labels, mem, flat, outputs⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  exact ⟨y, paths y hy, rfl⟩

#print axioms Tapes.failure_law
#print axioms Tapes.realize
#print axioms tape_producer

end CVPRelease.CacheLeaf
