import ExactCVP.ReleaseLeafPortsPlaced

/-! # Reusing weight and variance outputs without descriptor reconstruction -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

/-- The extra caller words start immediately after the child base.
No array extent or precomputed precision is among them. -/
def extra (q : Request d r D c) (a : Bases) (k : ℕ) : List ℤ :=
  [(15*d+r : ℕ),q.nOrig,a.free,a.rows,a.mat,k]

/-- The weight output, live chart and additional caller words.
This part can already be resident before the variance routine. -/
structure Waiting (q : Request d r D c) (a : Bases) (k : ℕ) (m : Memory) : Prop where
  children : m 221 = (q.xs.length : ℤ)
  sums : m 223 = (a.sums : ℤ)
  table : m 224 = (a.table : ℤ)
  caller : WordsAt m 225 (extra q a k)
  shared : ScaledWeights.Handoff q (bases q a) m
  rows : WordsAt m a.rows q.base.leaf.problem.rows
  matrix : WordsAt m a.mat (zm (Shear.T q.M q.J))

/-- Only the two live pointers of the original handoff need to match.
The chart rows can be taken directly in the cache's descending order. -/
theorem of_handoff {w : PickRow.Bases} (full : LinearIndependent ℚ q.A.col)
    (hs : w.sums = a.sums) (ht : w.table = a.table)
    (children : m 221 = (q.xs.length : ℤ)) (sums : m 223 = (w.sums : ℤ))
    (table : m 224 = (w.table : ℤ)) (caller : WordsAt m 225 (extra q a k))
    (shared : ScaledWeights.Handoff q w m)
    (rows : WordsAt m a.rows (LevelReuse.rows (LevelReuse.prepare q.A q.t) q.M q.J q.hk))
    (matrix : WordsAt m a.mat (zm (Shear.T q.M q.J))) :
    Waiting q a k m := by
  have cum := shared.cumulative
  have recs := shared.records
  rw [hs] at sums cum
  rw [ht] at table recs
  refine ⟨children,sums,table,caller,⟨cum,recs⟩,?_,matrix⟩
  rw [← VarianceRAM.Waiting.rows_eq q.base.leaf.problem full]
  exact rows

/-- In particular, the physical builder supplies 221, 223 and 224. -/
theorem of_builder {p : ℕ} {X : GramCore.Data D (15*d+r)} {y : GramCore.Column D}
    {scale : ℤ} (out : ScaledWeights.RequestOutput p X y scale q m)
    (matchPtr : ScaledWeights.Matching p q (bases q a))
    (caller : WordsAt m 225 (extra q a k)) (rows : WordsAt m a.rows q.base.leaf.problem.rows)
    (matrix : WordsAt m a.mat (zm (Shear.T q.M q.J))) : Waiting q a k m := by
  obtain ⟨sums,table,shared⟩ := ScaledWeights.handoff out matchPtr
  exact ⟨out.physical.built.table.inputs.count,sums,table,caller,shared,rows,matrix⟩

/-- Stride and pairs can be taken from the very same variance call.
The old reservation in 213 and the old precision in 255 are ignored. -/
theorem Waiting.input (h : Waiting q a k m)
    (v : VarianceRAM.Prepared (levelWidthSq q.A q.M q.J q.hk q.base.variance)
      a.qs q.base.leaf.w q.base.leaf.p m) : Input q a k m := by
  have caller := h.caller
  simp only [extra,wordsAt_cons,wordsAt_nil,and_true] at caller
  obtain ⟨n,o,f,rwds,mat,count⟩ := caller
  exact ⟨⟨h.children,h.sums,h.table,n,o,f,rwds,mat,count,v.cut,v.ptr,v.stride⟩,
    ⟨h.shared,h.rows,(ReverseRAM.widths_iff (x := q.base.leaf.problem)
      (a := q.base.leaf.reverse (bases q a))).mpr v.pairs,h.matrix⟩⟩

/-- For a preceding variance scan, only its output pairs have to avoid
the other four arrays. This extra separation is local to the composition. -/
structure Apart (q : Request d r D c) (a : Bases) : Prop where
  sums : Disjoint (rg a.qs (2*c)) (rg a.sums q.xs.length)
  records : Disjoint (rg a.qs (2*c)) (rg a.table (q.xs.length*(15*d+r-c)))
  rows : Disjoint (rg a.qs (2*c)) (rg a.rows (c*(2+2*(15*d+r))))
  matrix : Disjoint (rg a.qs (2*c)) (rg a.mat ((15*d+r)*(15*d+r)))

theorem Waiting.frame (h : Waiting q a k m) (b : Layout q a) (sep : Apart q a)
    (fr : SameOutside (VarianceRAM.writes a.qs c) m u) : Waiting q a k u := by
  have low (j : ℕ) (lo : 221 ≤ j) (hi : j ≤ 230) : u j = m j := by
    have := b.qsHigh
    exact fr j (by rw [VarianceRAM.mem_writes]; omega)
  have miss {base len : ℕ} (hi : 256 < base)
      (away : Disjoint (rg a.qs (2*c)) (rg base len)) :
      Disjoint (VarianceRAM.writes a.qs c) (rg base len) := by
    apply Finset.disjoint_right.mpr
    intro j hj
    have := Finset.disjoint_right.mp away hj
    rw [mem_rg] at hj this
    rw [VarianceRAM.mem_writes]
    omega
  refine ⟨(low _ le_rfl (by decide)).trans h.children,
    (low _ (by decide) (by decide)).trans h.sums,(low _ (by decide) (by decide)).trans h.table,?_,
    h.shared.frame fr (miss b.sumsHigh sep.sums) (miss b.tableHigh sep.records),
    wordsAt_frame h.rows fr ?_,wordsAt_frame h.matrix fr ?_⟩
  · intro j
    have : j.val < 6 := j.isLt
    exact (low _ (by omega) (by omega)).trans (h.caller j)
  · rw [q.base.leaf.problem.rows_length]
    exact miss b.rowsHigh sep.rows
  · rw [ShearRAM.matrix_length]
    exact miss b.matHigh sep.matrix

#print axioms of_handoff
#print axioms of_builder
#print axioms Waiting.input
#print axioms Waiting.frame

end CVPRelease.LeafPorts
