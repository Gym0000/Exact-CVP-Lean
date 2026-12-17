import ExactCVP.ReleaseCacheLeafTrace

/-! # Consuming a full resident CacheRAM table without moving its rows -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open LevelReuse (Cache)
open EndLeaf (Request)
open LeafPorts (Bases job)
open CacheRAM (Materialized targets predecessors diagonals denominator cells shearPointers)
open CVPRelease.Flow (Exit)

variable {d r m n c k g delta : ℕ} {q : Request d r m c} {C : Cache (15*d+r)}
    {a : Bases} {u : Memory}

/-- The cache already contains both required diagonals in ascending order. -/
def variancePointers (g n delta qs : ℕ) : VarianceRAM.Bases :=
  ⟨predecessors g n, diagonals g n, delta, qs⟩

/-- The scale descriptor can point back logically to the resident scale
word. No equality to a scale computed from reduced rational inputs is used. -/
theorem of_materialized (resident : Materialized g C u)
    (matrix : WordsAt u a.mat (zm (Shear.T q.M q.J)))
    (deltas : WordsAt u delta (vw (fields C q).delta))
    (scan : WordsAt u 200 [predecessors g (15*d+r), diagonals g (15*d+r), delta,
      u (denominator g (15*d+r)), q.base.variance.num, q.base.variance.den])
    (batch : WordsAt u 210 [(15*d+r : ℕ), c, g, targets g (15*d+r), a.mat, a.rows])
    (children : u 221 = (q.xs.length : ℤ)) (desc : WordsAt u 223 (LeafPorts.descriptor q a k))
    (cut : WordsAt u 251 [c, a.qs]) (sums : WordsAt u a.sums (LeafPorts.cumulative q))
    (records : WordsAt u a.table (q.xs.flatMap vw)) :
    Input C q a k (shearPointers g (15*d+r) a.mat a.rows)
      (variancePointers g (15*d+r) delta a.qs) u := by
  rw [resident.den] at scan
  simp only [wordsAt_cons, wordsAt_nil, and_true] at batch cut
  obtain ⟨count, index, lines, tgt, mat, dst⟩ := batch
  have h := (resident.cacheAt matrix a.rows).batch q.hk count index lines tgt mat dst
  exact ⟨h, ⟨scan, cut.1, cut.2, CenterRAM.coord_fields.mpr fun i => resident.prev (i.castLE q.hk),
    CenterRAM.coord_fields.mpr fun i => resident.diag (i.castLE q.hk), deltas⟩,
    children, desc, sums, records⟩

/-- The scaled weights handoff supplies both immutable arrays and three
low register values. The remaining descriptors are ordinary caller words. -/
theorem of_builder {p : ℕ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {D : ℤ} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    (out : ScaledWeights.RequestOutput p X y D q u)
    (matchPtr : ScaledWeights.Matching p q (LeafPorts.bases q a))
    (rows : RowsInput (GramRebase.cache D X y) q s u)
    (var : Diagonals (fields (GramRebase.cache D X y) q) v u)
    (caller : WordsAt u 225 (LeafPorts.extra q a k)) :
    Input (GramRebase.cache D X y) q a k s v u := by
  obtain ⟨sums, table, shared⟩ := ScaledWeights.handoff out matchPtr
  exact ⟨rows, var, out.physical.built.table.inputs.count,
    wordsAt_cons.mpr ⟨sums, wordsAt_cons.mpr ⟨table, caller⟩⟩,
    CenterRAM.coord_fields.mpr ((PickRow.cumulative_iff _).mp shared.cumulative), shared.records⟩

/-- At the original scale this entry condition specializes to the
preexisting LeafPorts interface, including all the raw arrays. -/
theorem canonical_iff {v : VarianceRAM.Bases} :
    CacheInput (LevelReuse.prepare q.A q.t) q a k v u ↔ LeafPorts.CacheInput q a k v u := by
  constructor
  · rintro ⟨wait, ptr, d⟩
    exact ⟨wait, ptr, d.desc, d.cut, d.dst, d.ds, d.es, d.deltas⟩
  · intro h
    exact ⟨h.waiting, h.matchPtr, h.desc, h.cut, h.dst, h.ds, h.es, h.deltas⟩

/-- Optional retention for a later request. If the caller keeps its cache
away from all outputs, every word survives every prefix of this same path. -/
theorem Accounting.resident {P : Program} {z w : State} {j price : ℕ} {E : Finset ℕ}
    {x : Exit (List (LeafBatch.Row (15*d+r)))} {F : Cache n}
    (cost : Accounting q a k P z w j price E x) (old : Materialized g F z.mem)
    (apart : Disjoint (E ∪ LeafBatch.area (job q a k w.pc) 0 k) (rg g (cells n))) :
    ∃ states ops, LeafBatch.Trace P z.pc (w.pc+600) (E ∪ LeafBatch.area (job q a k w.pc) 0 k)
      z x.state x.ticks states ops ∧ states j = w ∧
      x.state.time = z.time + ∑ i ∈ Finset.range x.ticks,
        LinftySVP.Algorithm.instructionCost (states i).mem (ops i) ∧
      ∀ i ≤ x.ticks, WordsAt (states i).mem g (CacheRAM.words F) := by
  obtain ⟨states, ops, tr, mid, exactPrice, _, _, prefixes, _⟩ := cost
  exact ⟨states, ops, tr, mid, exactPrice, fun i hi => wordsAt_frame old.flat
    (prefixes i hi).2.1 (by rw [CacheRAM.words_length]; exact apart)⟩

#print axioms variancePointers
#print axioms of_materialized
#print axioms of_builder
#print axioms canonical_iff
#print axioms Accounting.resident

end CVPRelease.CacheLeaf
