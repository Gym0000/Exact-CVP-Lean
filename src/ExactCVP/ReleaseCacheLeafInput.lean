import ExactCVP.ReleaseCacheLeafRuns

/-! # Raw inputs and the frame between the two integer readers -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber RationalChart
open LevelReuse (Cache)
open EndLeaf (Request)
open LeafPorts (Bases Waiting)

variable {d r m c k : ℕ} {q : Request d r m c} {C : Cache (15*d+r)}
    {a : Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases} {u z : Memory}

/-- The six-word variance descriptor and the three unnormalized diagonals.
The precision register is initialized by the code itself. -/
structure Diagonals (x : VarianceRAM.Data c) (v : VarianceRAM.Bases) (u : Memory) : Prop where
  desc : WordsAt u 200 (VarianceRAM.descriptor x v)
  cut : u 251 = (c : ℤ)
  dst : u 252 = (v.qs : ℤ)
  ds : WordsAt u v.d (vw x.d)
  es : WordsAt u v.e (vw x.e)
  deltas : WordsAt u v.delta (vw x.delta)

/-- Entry to the original 712 instructions, parameterized by the cache
actually in memory. The rows have already been written at this entry. -/
structure CacheInput (C : Cache (15*d+r)) (q : Request d r m c) (a : Bases) (k : ℕ)
    (v : VarianceRAM.Bases) (u : Memory) : Prop where
  waiting : Waiting q a k u
  matchPtr : v.qs = a.qs
  diag : Diagonals (fields C q) v u

/-- Entry before either rational array has been written. The two controls
at 251 and 252 and the six controls at 210 through 215 are simultaneous. -/
structure Input (C : Cache (15*d+r)) (q : Request d r m c) (a : Bases) (k : ℕ)
    (s : ShearRAM.Pointers) (v : VarianceRAM.Bases) (u : Memory) : Prop where
  shear : RowsInput C q s u
  diag : Diagonals (fields C q) v u
  children : u 221 = (q.xs.length : ℤ)
  desc : WordsAt u 223 (LeafPorts.descriptor q a k)
  sums : WordsAt u a.sums (LeafPorts.cumulative q)
  records : WordsAt u a.table (q.xs.flatMap vw)

/-- Only arrays still live across a write have to avoid it. In particular
the variance output may reuse the old row sources. -/
structure Layout (q : Request d r m c) (a : Bases) (s : ShearRAM.Pointers)
    (v : VarianceRAM.Bases) : Prop where
  ports : LeafPorts.Layout q a
  apart : LeafPorts.Apart q a
  batch : ShearRAM.Separated s (15*d+r) c
  scan : VarianceRAM.Separate v c
  rows : s.dst = a.rows
  matrix : s.matrix = a.mat
  pairs : v.qs = a.qs
  sums : Disjoint (rg s.dst (c*ShearRAM.rowLen (15*d+r))) (rg a.sums q.xs.length)
  records : Disjoint (rg s.dst (c*ShearRAM.rowLen (15*d+r))) (rg a.table (q.xs.length*(15*d+r-c)))
  ds : Disjoint (rg s.dst (c*ShearRAM.rowLen (15*d+r))) (rg v.d c)
  es : Disjoint (rg s.dst (c*ShearRAM.rowLen (15*d+r))) (rg v.e c)
  deltas : Disjoint (rg s.dst (c*ShearRAM.rowLen (15*d+r))) (rg v.delta c)

/-- Expansion with no precomputed rows, rational pairs, maximum, stride,
tape length, or supplied bit bounds. -/
theorem input_iff :
    Input C q a k s v u ↔
      WordsAt u 200 [v.d, v.e, v.delta, C.denominator, q.base.variance.num, q.base.variance.den] ∧
      WordsAt u 210 [(15*d+r : ℕ), c, s.line, s.target, s.matrix, s.dst] ∧
      u 221 = (q.xs.length : ℤ) ∧ WordsAt u 223 (LeafPorts.descriptor q a k) ∧
      WordsAt u 251 [c, v.qs] ∧
      WordsAt u s.line (zm (ShearRAM.cacheLines C q.hk)) ∧
      WordsAt u s.target (vw (ShearRAM.cacheTargets C q.hk)) ∧
      WordsAt u s.matrix (zm (Shear.T q.M q.J)) ∧
      WordsAt u v.d (vw fun i : Fin c => C.before (i.castLE q.hk)) ∧
      WordsAt u v.e (vw fun i : Fin c => C.entries (i.castLE q.hk) (i.castLE q.hk)) ∧
      WordsAt u v.delta (vw fun i : Fin c => Shear.T q.M q.J (i.castLE q.hk) (i.castLE q.hk)) ∧
      WordsAt u a.sums (LeafPorts.cumulative q) ∧ WordsAt u a.table (q.xs.flatMap vw) := by
  simp only [wordsAt_cons, wordsAt_nil, and_true]
  constructor
  · rintro ⟨h, g, child, caller, sums, records⟩
    have desc := g.desc
    simp only [VarianceRAM.descriptor, wordsAt_cons, wordsAt_nil, and_true] at desc
    exact ⟨desc, ⟨h.count, h.cut, h.linePtr, h.targetPtr, h.base, h.dest⟩, child, caller,
      ⟨g.cut, g.dst⟩, h.lines, h.targets, h.matrix, g.ds, g.es, g.deltas, sums, records⟩
  · rintro ⟨desc, ⟨n, cut, l, t, mat, dst⟩, child, caller, ⟨i, j⟩, lines, targets, matrix,
      ds, es, deltas, sums, records⟩
    exact ⟨⟨n, cut, l, t, mat, dst, lines, targets, matrix⟩,
      ⟨by simp only [VarianceRAM.descriptor, wordsAt_cons, wordsAt_nil, and_true]
          exact desc, i, j, ds, es, deltas⟩, child, caller, sums, records⟩

theorem Diagonals.frame {x : VarianceRAM.Data c} {E : Finset ℕ}
    (h : Diagonals x v u) (fr : SameOutside E u z)
    (lo : ∀ j, 200 ≤ j → j ≤ 252 → j ∉ E)
    (ds : Disjoint E (rg v.d c)) (es : Disjoint E (rg v.e c))
    (deltas : Disjoint E (rg v.delta c)) : Diagonals x v z := by
  refine ⟨?_, (fr _ (lo _ (by decide) (by decide))).trans h.cut,
    (fr _ (lo _ (by decide) le_rfl)).trans h.dst, wordsAt_frame h.ds fr ?_,
    wordsAt_frame h.es fr ?_, wordsAt_frame h.deltas fr ?_⟩
  · intro i
    have : i.val < 6 := i.isLt
    exact (fr _ (lo _ (by omega) (by omega))).trans (h.desc i)
  · simpa only [vw, List.length_ofFn] using ds
  · simpa only [vw, List.length_ofFn] using es
  · simpa only [vw, List.length_ofFn] using deltas

/-- All the input survives the complete row pass and every prefix of it. -/
theorem Input.frame (h : Input C q a k s v u) (b : Layout q a s v)
    (fr : SameOutside (ShearRAM.batchWrites s.dst (15*d+r) c) u z) :
    Input C q a k s v z := by
  let E := ShearRAM.batchWrites s.dst (15*d+r) c
  have lo (j : ℕ) (low : 200 ≤ j) (high : j ≤ 252) : j ∉ E := by
    have := b.batch.dst
    unfold E ShearRAM.batchWrites
    rw [ShearRAM.mem_footprint]
    omega
  have miss {base len : ℕ} (hi : 256 < base)
      (dis : Disjoint (rg s.dst (c*ShearRAM.rowLen (15*d+r))) (rg base len)) :
      Disjoint E (rg base len) := by
    apply Finset.disjoint_right.mpr
    intro i hi'
    have := Finset.disjoint_right.mp dis hi'
    rw [mem_rg] at hi' this
    unfold E ShearRAM.batchWrites
    rw [ShearRAM.mem_footprint]
    omega
  refine ⟨h.shear.frame (b.batch.batch 0) fr, h.diag.frame fr lo
    (miss b.scan.dHigh b.ds) (miss b.scan.eHigh b.es) (miss b.scan.deltaHigh b.deltas),
    (fr _ (lo _ (by decide) (by decide))).trans h.children, ?_,
    wordsAt_frame h.sums fr ?_, wordsAt_frame h.records fr ?_⟩
  · intro i
    have : i.val < 8 := i.isLt
    exact (fr _ (lo _ (by omega) (by omega))).trans (h.desc i)
  · rw [LeafPorts.cumulative, vw, List.length_ofFn]
    exact miss b.ports.sumsHigh b.sums
  · rw [PickRow.flat_length]
    exact miss b.ports.tableHigh b.records

theorem Input.handoff (h : Input C q a k s v u) (b : Layout q a s v)
    (rows : WordsAt u s.dst q.base.leaf.problem.rows) : CacheInput C q a k v u := by
  obtain ⟨p, desc⟩ := wordsAt_cons.mp h.desc
  obtain ⟨t, caller⟩ := wordsAt_cons.mp desc
  have mat := h.shear.matrix
  rw [b.matrix] at mat
  rw [b.rows] at rows
  exact ⟨⟨h.children, p, t, caller, ⟨(PickRow.cumulative_iff _).mpr
    (CenterRAM.coord_fields.mp h.sums), h.records⟩, rows, mat⟩, b.pairs, h.diag⟩

/-- Precision uses just cell 255. No initial value there is needed. -/
theorem CacheInput.after (h : CacheInput C q a k v u) (b : LeafPorts.Layout q a)
    (sep : VarianceRAM.Separate v c) (fr : SameOutside {255} u z)
    (prec : z 255 = ((q.nOrig^3 : ℕ) : ℤ)) :
    VarianceRAM.Input (fields C q) v q.base.leaf.p z ∧ Waiting q a k z := by
  have miss {base : ℕ} {len : ℕ} (hi : 256 < base) : Disjoint ({255} : Finset ℕ) (rg base len) := by
    rw [Finset.disjoint_singleton_left, mem_rg]
    omega
  have g := h.diag.frame fr (fun _ _ _ => by rw [Finset.mem_singleton]; omega)
    (miss sep.dHigh) (miss sep.eHigh) (miss sep.deltaHigh)
  have w := h.waiting
  refine ⟨VarianceRAM.input_iff.mpr ⟨g.desc, g.cut, g.dst, prec, g.ds, g.es, g.deltas⟩,
    ⟨(fr _ (by decide)).trans w.children, (fr _ (by decide)).trans w.sums,
      (fr _ (by decide)).trans w.table, ?_,
      w.shared.frame fr (miss b.sumsHigh) (miss b.tableHigh),
      wordsAt_frame w.rows fr (miss b.rowsHigh), wordsAt_frame w.matrix fr (miss b.matHigh)⟩⟩
  intro i
  have : i.val < 6 := i.isLt
  exact (fr _ (by rw [Finset.mem_singleton]; omega)).trans (w.caller i)

#print axioms input_iff
#print axioms Input.frame
#print axioms Input.handoff
#print axioms CacheInput.after

end CVPRelease.CacheLeaf
