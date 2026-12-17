import ExactCVP.ReleaseScaledWeightsBridge

/-! # From the projected entry to the full EndLeaf input in 270 code locations -/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory bits State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open WeightJoin (scoreBase rowBase sums limit ticks precision)
open EndLeaf (Request)

variable {m d r k p mat dst : ℕ} {q : Request d r m k} {a : PickRow.Bases}
    {X : Data m (15*d+r)} {y : Column m} {D : ℤ} {tape : Scalar.Tape q.reader.count}
    {u : Memory} {P : Program} {s : State}

/-- The optional adapter also reads two pointers. Account for these words
by widening the variance field budget. -/
def pointerBits (q : Request d r m k) (a : PickRow.Bases) (mat : ℕ) :=
  ScalarBounds.ratBits (Pick.qSq q.Q q.nOrig q.i) + a.src.size + mat.size

def buildWindow (p : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) (a : PickRow.Bases) (mat : ℕ) :=
  let N := q.xs.length
  let h := 15*d+r-k
  let g := GramActual.field m (15*d+r) (basisBits X y)
  WeightJoin.window (scoreBase p m h N) N (g + WeightJoin.tableBits q.xs.get)
    m h (g + bits D) (pointerBits q a mat) (precision N q.nOrig)

def buildFee (p : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) (a : PickRow.Bases) (mat pc : ℕ) :=
  let N := q.xs.length
  let h := 15*d+r-k
  let g := GramActual.field m (15*d+r) (basisBits X y)
  2*((N+1)*feePoly p.size m h N.size (g + WeightJoin.tableBits q.xs.get)
    (g + bits D) (pointerBits q a mat) (precision N q.nOrig) (pc+9).size)

theorem bridge_handoff (h : Handoff q a u) (hs : 256 < a.sums) (ht : 256 < a.table)
    (fr : SameOutside bridgeWrites u v) : Handoff q a v := by
  apply h.frame fr
  all_goals
    apply Finset.disjoint_left.mpr
    simp only [bridgeWrites, Finset.mem_union, mem_rg]
    intro i inside hit
    omega

/-- The adapter receives the actual two builder outputs. The old contents
of the prefix and score arrays are unconstrained. -/
theorem build_runs (rep : GramRebase.Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (high : 258 ≤ p)
    (entry : RequestInput p X y D q u)
    (ptr : Matching p q a) (lay : EndLeaf.Layout (q.withTape tape) a mat dst)
    (sep : Apart q a mat (scoreBase p m (15*d+r-k) q.xs.length))
    (extra : Side q tape a mat dst u) :
    let h := 15*d+r-k
    let N := q.xs.length
    let o := scoreBase p m h N
    let b := precision N q.nOrig
    Runs (buildWindow p X y D q a mat) buildText u (ticks m h N b + 9) (buildWrites o N)
      (EndLeaf.Input (q.withTape tape) a mat dst) := by
  intro h N o b
  let W := buildWindow p X y D q a mat
  have hv : ScalarBounds.ratBits (Pick.qSq q.Q q.nOrig q.i) ≤ pointerBits q a mat :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have size := cut_bounds (k := k) rep full (basis_small X y) le_rfl
    (WeightJoin.table_bound q.xs.get le_rfl) hv
  have low : 258 ≤ o := by unfold o scoreBase rowBase WeightJoin.targetBase; omega
  have bound : limit o N ≤ W.hi := le_rfl
  have room : 258 ≤ W.hi := by unfold limit sums WeightJoin.weights WeightJoin.pairs at bound; omega
  have hc : a.sums ≤ W.hi := ptr.cumulative.le.trans ((Nat.le_add_right ..).trans bound)
  have ht : a.table ≤ W.hi := by
    rw [ptr.records]
    unfold limit sums WeightJoin.weights WeightJoin.pairs o scoreBase h at bound
    omega
  have hn : N ≤ W.hi := (Nat.le_add_left ..).trans bound
  have wide : a.src.size + mat.size + q.base.leaf.p ≤ W.width := by
    let g := GramActual.field m (15*d+r) (basisBits X y)
    let w := g + WeightJoin.tableBits q.xs.get
    have small := WeighAll.width_small (WeightJoin.pairWidth w m h (g+bits D))
      (pointerBits q a mat) b
    apply le_trans _ small
    change a.src.size + mat.size + Nat.pow q.nOrig 3 ≤ _
    unfold pointerBits b precision
    omega
  apply (cut_runs (W := W) (n := q.nOrig) rep full q.hk q.pos (q.base.variance_pos hq)
    high bound size le_rfl entry).seq
  intro z fr out
  obtain ⟨pc, pt, shared⟩ := handoff out ptr
  have saved := extra.frame lay sep low (fr.mono Finset.subset_union_left)
  have tail := saved.tail
  simp only [wordsAt_cons, wordsAt_nil, and_true] at tail
  obtain ⟨v, path, pick, table, matrix⟩ := bridge_exact room hc ht hn wide pc pt
    out.physical.built.table.inputs.count tail.2 saved.src saved.shear
  have last := extra.frame lay sep low (fr.union_trans path.frame)
  have data := bridge_handoff shared lay.reader.sumsHigh lay.reader.tableHigh path.frame
  exact path.runs ⟨⟨pick, table, last.reverse, last.tail, data.cumulative, data.records,
    last.rows, last.pairs⟩, last.tags, last.matrix, matrix, last.dest⟩

theorem build_rate (p : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (q : Request d r m k) (a : PickRow.Bases) (mat pc : ℕ) :
    let N := q.xs.length
    let h := 15*d+r-k
    let b := precision N q.nOrig
    (buildWindow p X y D q a mat).unit (pc+270) * (ticks m h N b+9) ≤
      buildFee p X y D q a mat pc := by
  intro N h b
  let g := GramActual.field m (15*d+r) (basisBits X y)
  let w := g + WeightJoin.tableBits q.xs.get
  have cap : ticks m h N b + 9 ≤ 2*ticks m h N b := by rw [WeightJoin.ticks_eq]; omega
  refine (Nat.mul_le_mul_left _ cap).trans ?_
  rw [Nat.mul_left_comm _ 2]
  exact Nat.mul_le_mul_left 2 (fee_le p m h N w (g+bits D) (pointerBits q a mat) b (pc+9))

/-- The full charge includes fetching the adapter instructions and executing
their updates at the actual return address of the builder. -/
theorem build_placed (rep : GramRebase.Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (high : 258 ≤ p)
    (entry : RequestInput p X y D q s.mem)
    (ptr : Matching p q a) (lay : EndLeaf.Layout (q.withTape tape) a mat dst)
    (sep : Apart q a mat (scoreBase p m (15*d+r-k) q.xs.length))
    (extra : Side q tape a mat dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered buildText) s.pc)) :
    let N := q.xs.length
    let h := 15*d+r-k
    let b := precision N q.nOrig
    let o := scoreBase p m h N
    ∃ z j, PickRow.Charged (buildWindow p X y D q a mat) P buildText s z j
      (ticks m h N b+9) (buildFee p X y D q a mat s.pc) (buildWrites o N) ∧
      EndLeaf.Input (q.withTape tape) a mat dst z.mem := by
  intro N h b o
  obtain ⟨u, j, steps, bound, ready, fr, written⟩ :=
    build_runs rep full hq high entry ptr lay sep extra
  obtain ⟨z, mem, ret⟩ := PickRow.returning live steps fr written
  exact ⟨z, j, ret.charge build_clean bound (build_rate ..) code, mem.symm ▸ ready⟩

#print axioms pointerBits
#print axioms buildWindow
#print axioms buildFee
#print axioms bridge_handoff
#print axioms build_runs
#print axioms build_rate
#print axioms build_placed

end CVPRelease.ScaledWeights
