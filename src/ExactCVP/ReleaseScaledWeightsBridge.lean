import ExactCVP.ReleaseScaledWeightsReader

/-!
# Paid register handoff to a prepared leaf

The builder leaves the three shared descriptors in 221, 223 and 224.
Two additional caller words in 236 and 237 hold the original tape
and shear bases. The reverse precision is already in 255. This optional
adapter preserves the total in 25 and writes no high word.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

def bridgeOps : Ops :=
  [.const r[214] 1, .mul r[210] r[223] r[214], .mul r[211] r[221] r[214],
   .const r[212] 2, .add r[212] r[255] r[212], .mul r[213] r[236] r[214],
   .mul r[217] r[224] r[214], .mul r[218] r[237] r[214], .const r[214] 0]

def bridge : Text := block bridgeOps
def bridgeWrites := rg 210 5 ∪ rg 217 2
def buildText : Text := .seq WeightJoin.text bridge
def buildWrites (o N : ℕ) := WeightJoin.writes o N ∪ bridgeWrites
def readText : Text := .seq buildText EndLeaf.text

theorem build_size : (lowered buildText).size = 270 := rfl
theorem read_size : (lowered readText).size = 794 := rfl

theorem build_clean : coinFree (lowered buildText) = true :=
  coinFree_seq WeightJoin.clean (b := bridge) rfl

theorem read_clean : coinFree (lowered readText) = true :=
  coinFree_seq build_clean EndLeaf.text_clean

variable {W : Window} {u v : Memory} {d r m k mat : ℕ}
    {a : PickRow.Bases} {q : Request d r m k}

theorem bridge_exact {N b : ℕ}
    (room : 258 ≤ W.hi) (hc : a.sums ≤ W.hi) (ht : a.table ≤ W.hi) (hn : N ≤ W.hi)
    (hw : a.src.size + mat.size + b ≤ W.width)
    (sums : u 223 = (a.sums : ℤ)) (rows : u 224 = (a.table : ℤ))
    (count : u 221 = (N : ℤ)) (precision : u 255 = (b : ℤ))
    (tape : u 236 = (a.src : ℤ)) (shear : u 237 = (mat : ℤ)) :
    ∃ v, Edge.ExactRun W bridge u v 9 bridgeWrites ∧
      WordsAt v 210 [a.sums,N,(b+2 : ℕ),a.src,0] ∧ v 217 = (a.table : ℤ) ∧
      v 218 = (mat : ℤ) := by
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have two : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have wc := address_word (w := W) hc
  have wt := address_word (w := W) ht
  have wn := address_word (w := W) hn
  have wb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have fit : W.width ≤ (W.env 0).width := by simp only [Window.env]; omega
  have bs : bits (a.src : ℤ) ≤ (W.env 0).width := show a.src.size ≤ _ by omega
  have bm : bits (mat : ℤ) ≤ (W.env 0).width := show mat.size ≤ _ by omega
  have bb : bits (b : ℤ) ≤ (W.env 0).width := show b.size ≤ _ by omega
  simp at wc wt wn bs bm bb
  have safe : safeBlock W bridgeOps u := by
    simp [bridgeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, sums, rows, count, precision, tape, shear]
    omega
  have wr : writesIn bridgeWrites bridgeOps u := by
    simp [bridgeWrites, bridgeOps, writesIn, Named.Op.lower, writeAddress, mem_rg]
  refine ⟨_, Edge.ExactRun.ofBlock bridgeOps safe wr, ?_, ?_, ?_⟩
  all_goals
    simp [bridgeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      sums, rows, count, precision, tape, shear, wordsAt_cons, wordsAt_nil]

/-- The remaining reader inputs are independent of the generated weights.
The destination vectors may have arbitrary contents. -/
structure Side (q : Request d r m k) (tape : Scalar.Tape q.reader.count)
    (a : PickRow.Bases) (mat dst : ℕ) (u : Memory) : Prop where
  src : u 236 = (a.src : ℤ)
  shear : u 237 = (mat : ℤ)
  dest : u 219 = (dst : ℤ)
  reverse : WordsAt u 248 [(15*d+r : ℕ),a.rows,a.vec,k,a.qs]
  tail : WordsAt u 254 [ScalarBounds.tapeBound q.base.leaf.w q.base.leaf.p,q.base.leaf.p]
  rows : WordsAt u a.rows q.base.leaf.problem.rows
  pairs : WordsAt u a.qs q.base.leaf.problem.widths
  tags : Pilot.B.Tagged u a.src (List.ofFn tape)
  matrix : WordsAt u mat (zm (Shear.T q.M q.J))

variable {dst o : ℕ} {tape : Scalar.Tape q.reader.count}

/-- The four pre-existing leaf arrays need only avoid the builder's output area. -/
structure Apart (q : Request d r m k) (a : PickRow.Bases) (mat o : ℕ) : Prop where
  rows : Disjoint (rg o (5*q.xs.length)) (rg a.rows (k*(2+2*(15*d+r))))
  pairs : Disjoint (rg o (5*q.xs.length)) (rg a.qs (2*k))
  tags : Disjoint (rg o (5*q.xs.length)) (rg a.src q.reader.count)
  matrix : Disjoint (rg o (5*q.xs.length)) (rg mat ((15*d+r)*(15*d+r)))

theorem Side.frame (h : Side q tape a mat dst u)
    (lay : EndLeaf.Layout (q.withTape tape) a mat dst) (sep : Apart q a mat o)
    (high : 258 ≤ o) (fr : SameOutside (buildWrites o q.xs.length) u v) :
    Side q tape a mat dst v := by
  have low (i : ℕ) (ok : i = 219 ∨ 236 ≤ i ∧ i ≤ 255) : v i = u i := by
    apply fr
    simp only [buildWrites, bridgeWrites, Finset.mem_union, WeightJoin.mem_writes, mem_rg]
    omega
  have kept {base len j : ℕ} (lo : 256 < base)
      (away : Disjoint (rg o (5*q.xs.length)) (rg base len)) (small : j < len) :
      v (base+j) = u (base+j) := by
    have outside := Finset.disjoint_right.mp away (mem_rg.mpr
      ⟨Nat.le_add_right base j, Nat.add_lt_add_left small base⟩)
    apply fr
    rw [mem_rg] at outside
    simp only [buildWrites, bridgeWrites, Finset.mem_union, WeightJoin.mem_writes, mem_rg,
      WeightJoin.limit, WeightJoin.sums, WeightJoin.weights, WeightJoin.pairs]
    omega
  refine ⟨(low 236 (by decide)).trans h.src, (low 237 (by decide)).trans h.shear,
    (low 219 (by decide)).trans h.dest, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val < 5 := i.isLt
    exact (low _ (by omega)).trans (h.reverse i)
  · intro i
    have hi : i.val < 2 := i.isLt
    exact (low _ (by omega)).trans (h.tail i)
  · exact fun i => (kept lay.reader.rowsHigh sep.rows
      (i.isLt.trans_eq q.base.leaf.problem.rows_length)).trans (h.rows i)
  · exact fun i => (kept lay.reader.qsHigh sep.pairs
      (i.isLt.trans_eq q.base.leaf.problem.widths_length)).trans (h.pairs i)
  · exact Draw.tagged_ofFn_iff.mpr fun i => (kept (by have := lay.reader.srcHigh; omega)
      sep.tags i.isLt).trans (Draw.tagged_ofFn_iff.mp h.tags i)
  · exact fun i => (kept lay.matrixHigh sep.matrix
      (i.isLt.trans_eq (ShearRAM.matrix_length _))).trans (h.matrix i)

#print axioms bridgeOps
#print axioms bridge
#print axioms buildText
#print axioms readText
#print axioms bridge_exact
#print axioms build_clean
#print axioms read_clean
#print axioms Side.frame

end CVPRelease.ScaledWeights
