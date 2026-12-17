import ExactCVP.ReleaseScaledWeightsCost

/-!
# Shared input for a matching EndLeaf request

The request supplies its original variance. The builder header uses the
derived variance at the selected level. The same stored records and sums
serve every original tape, including tapes whose categorical draw times out.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory bits Program State)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open WeightJoin (rowBase scoreBase sums precision ticks writes text window program Execution)
open EndLeaf (Request)

variable {m d r k p : ℕ} {q : Request d r m k} {a : PickRow.Bases}
    {X : Data m (15*d+r)} {y : Column m} {D : ℤ} {s : State} {P : Program}
    {u v : Memory}

/-- The two shared pointers may be read from registers 223 and 224 at return. -/
structure Matching (p : ℕ) (q : Request d r m k) (a : PickRow.Bases) : Prop where
  cumulative : a.sums = sums (scoreBase p m (15*d+r-k) q.xs.length) q.xs.length
  records : a.table = rowBase p m (15*d+r-k)

def bases (p : ℕ) (q : Request d r m k) (src vec rows qs : ℕ) : PickRow.Bases :=
  ⟨sums (scoreBase p m (15*d+r-k) q.xs.length) q.xs.length,
    rowBase p m (15*d+r-k), src, vec, rows, qs⟩

theorem matching (p : ℕ) (q : Request d r m k) (src vec rows qs : ℕ) :
    Matching p q (bases p q src vec rows qs) := ⟨rfl, rfl⟩

/-- Only the two live arrays are needed once the pointers have been saved. -/
structure Handoff (q : Request d r m k) (a : PickRow.Bases) (u : Memory) : Prop where
  cumulative : PickRow.Cumulative q.base.leaf.tab a.sums u
  records : WordsAt u a.table (q.xs.flatMap vw)

theorem Handoff.sample (h : Handoff q a u) (tape : Scalar.Tape q.reader.count) :
    PickRow.Cumulative (q.withTape tape).leaf.tab a.sums u ∧
    WordsAt u a.table ((q.withTape tape).xs.flatMap vw) :=
  ⟨h.cumulative, h.records⟩

theorem Handoff.frame {E : Finset ℕ} (h : Handoff q a u) (fr : SameOutside E u v)
    (cum : Disjoint E (rg a.sums q.xs.length))
    (rows : Disjoint E (rg a.table (q.xs.length*(15*d+r-k)))) :
    Handoff q a v := by
  refine ⟨fun i => (fr _ ?_).trans (h.cumulative i), ?_⟩
  · exact Finset.disjoint_right.mp cum (mem_rg.mpr ⟨Nat.le_add_right ..,
      Nat.add_lt_add_left i.isLt _⟩)
  · intro j
    have hj := j.isLt.trans_eq (PickRow.flat_length q.xs)
    exact (fr _ (Finset.disjoint_right.mp rows (mem_rg.mpr ⟨Nat.le_add_right ..,
      Nat.add_lt_add_left hj _⟩))).trans (h.records j)

abbrev RequestInput (p : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) :=
  Input p X y D k q.xs (Pick.qSq q.Q q.nOrig q.i) (precision q.xs.length q.nOrig)

abbrev RequestOutput (p : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) :=
  Output p X y D q.A q.t k q.xs q.pos (Pick.qSq q.Q q.nOrig q.i) q.nOrig

theorem handoff (out : RequestOutput p X y D q u) (matchPtr : Matching p q a) :
    u 223 = (a.sums : ℤ) ∧ u 224 = (a.table : ℤ) ∧ Handoff q a u := by
  refine ⟨out.physical.built.address.trans (congrArg Nat.cast matchPtr.cumulative.symm),
    out.physical.rowPtr.trans (congrArg Nat.cast matchPtr.records.symm), ?_, ?_⟩
  · rw [matchPtr.cumulative]
    exact (PickRow.cumulative_iff _).mpr out.shared.cell
  · rw [matchPtr.records, PickRow.records_iff]
    exact fun i => CenterRAM.coord_fields.mpr (out.physical.entry.children i)

/-- A composable producer requiring no chart, tape, sums or weights at entry. -/
theorem reader_runs (rep : GramRebase.Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (high : 258 ≤ p)
    (entry : RequestInput p X y D q u) :
    let N := q.xs.length
    let h := 15*d+r-k
    let o := scoreBase p m h N
    let b := precision N q.nOrig
    let w := inputBits (GramRebase.projected X y k) (GramCore.run X y k).target q.xs.get
    let W := window o N w m h (bits (GramRebase.scale X y D k))
      (ScalarBounds.ratBits (Pick.qSq q.Q q.nOrig q.i)) b
    Runs W text u (ticks m h N b) (writes o N) (fun z =>
      RequestOutput p X y D q z ∧ ∀ a, Matching p q a → Handoff q a z) := by
  intro N h o b w W
  apply (of_input (n := q.nOrig) (xs := q.xs) (Q := Pick.qSq q.Q q.nOrig q.i)
    rep full q.hk q.pos (q.base.variance_pos hq) high entry).result
  exact fun _ _ out => ⟨out, fun _ ptr => (handoff out ptr).2.2⟩

/-- The placed producer returns the cumulative data of the prepared reader
and its child records in the very state witnessing the charge. -/
theorem reader_placed (rep : GramRebase.Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (high : 258 ≤ p)
    (entry : RequestInput p X y D q s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let N := q.xs.length
    let h := 15*d+r-k
    let g := GramActual.field m (15*d+r) (basisBits X y)
    let w := g + WeightJoin.tableBits q.xs.get
    let e := g + bits D
    let f := ScalarBounds.ratBits (Pick.qSq q.Q q.nOrig q.i)
    let b := precision N q.nOrig
    ∃ z j, Execution P s z j p m h N w e f b (RequestOutput p X y D q) (RequestInput p X y D q) ∧
      ∀ a, Matching p q a → z.mem 223 = (a.sums : ℤ) ∧ z.mem 224 = (a.table : ℤ) ∧
        Handoff q a z.mem := by
  intro N h g w e f b
  obtain ⟨z, j, call⟩ := placed (n := q.nOrig) (xs := q.xs) (Q := Pick.qSq q.Q q.nOrig q.i)
    rep full q.hk q.pos (q.base.variance_pos hq) high (basis_small X y) le_rfl
    (WeightJoin.table_bound _ le_rfl) le_rfl entry live code
  exact ⟨z, j, call, fun _ ptr => handoff call.call.result ptr⟩

#print axioms bases
#print axioms matching
#print axioms Handoff.sample
#print axioms Handoff.frame
#print axioms handoff
#print axioms reader_runs
#print axioms reader_placed

end CVPRelease.ScaledWeights
