import ExactCVP.ReleaseLeafPortsLayout

/-! # Compact descriptors and the five immutable source arrays -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)
open CVP.BinaryFiber CVPBase RationalChart

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

/-- Signed word image of the inclusive array. -/
def cumulative (q : Request d r D c) :=
  vw fun i => (Weights.cumulative (Suffix.lookup q.base.leaf.tab) i : ℤ)

/-- The contiguous part of the descriptor. 223 and 224 are the two
outputs of ScaledWeights. The caller supplies the last six fields. -/
def descriptor (q : Request d r D c) (a : Bases) (k : ℕ) : List ℤ :=
  [a.sums,a.table,(15*d+r : ℕ),q.nOrig,a.free,a.rows,a.mat,k]

/-- Shared arrays, including the actual chart data used by the reader.
The two workspace fields in the Handoff index carry no memory obligations. -/
structure Arrays (q : Request d r D c) (a : Bases) (m : Memory) : Prop where
  shared : ScaledWeights.Handoff q (bases q a) m
  rows : WordsAt m a.rows q.base.leaf.problem.rows
  pairs : WordsAt m a.qs q.base.leaf.problem.widths
  matrix : WordsAt m a.mat (zm (Shear.T q.M q.J))

structure Input (q : Request d r D c) (a : Bases) (k : ℕ) (m : Memory) : Prop where
  regs : (params q a k).Regs m
  arrays : Arrays q a m

/-- Raw ABI, including the original rank and run-time mark count. -/
theorem input_iff :
    Input q a k m ↔
      m 221 = (q.xs.length : ℤ) ∧ WordsAt m 223 (descriptor q a k) ∧
      WordsAt m 251 [c,a.qs] ∧ m 254 = (stride q : ℤ) ∧
      WordsAt m a.sums (cumulative q) ∧ WordsAt m a.table (q.xs.flatMap vw) ∧
      WordsAt m a.rows q.base.leaf.problem.rows ∧ WordsAt m a.qs q.base.leaf.problem.widths ∧
      WordsAt m a.mat (zm (Shear.T q.M q.J)) := by
  simp only [descriptor,wordsAt_cons,wordsAt_nil,and_true,cumulative,CenterRAM.coord_fields,
    ← PickRow.cumulative_iff]
  constructor
  · rintro ⟨h,ar⟩
    exact ⟨h.children,⟨h.sums,h.table,h.rank,h.orig,h.free,h.rows,h.mat,h.batch⟩,
      ⟨h.cut,h.pairs⟩,h.stride,ar.shared.cumulative,ar.shared.records,ar.rows,ar.pairs,ar.matrix⟩
  · rintro ⟨n,⟨sums,records,rank,orig,free,rows,mat,count⟩,⟨cut,ptr⟩,st,cu,rs,rv,qs,mx⟩
    exact ⟨⟨n,sums,records,rank,orig,free,rows,mat,count,cut,ptr,st⟩,⟨⟨cu,rs⟩,rv,qs,mx⟩⟩

theorem Arrays.keep (h : Arrays q a m) (b : Layout q a)
    (same : ∀ j, 256 < j → j < a.free → u j = m j) : Arrays q a u := by
  have arr {base len : ℕ} {xs : List ℤ} (hi : 256 < base) (lo : base+len ≤ a.free)
      (e : xs.length = len) (v : WordsAt m base xs) : WordsAt u base xs := by
    intro i
    have := i.isLt.trans_eq e
    exact (same _ (by omega) (by omega)).trans (v i)
  refine ⟨⟨?_, arr b.tableHigh b.records (PickRow.flat_length q.xs) h.shared.records⟩,
    arr b.rowsHigh b.rows q.base.leaf.problem.rows_length h.rows,
    arr b.qsHigh b.pairs q.base.leaf.problem.widths_length h.pairs,
    arr b.matHigh b.matrix (ShearRAM.matrix_length _) h.matrix⟩
  intro i
  exact (same _ (b.sumsHigh.trans_le (Nat.le_add_right ..))
    ((Nat.add_lt_add_left i.isLt _).trans_le b.sums)).trans (h.shared.cumulative i)

theorem Input.frame (h : Input q a k m) (b : Layout q a) (f : SameOutside writes m u) :
    Input q a k u :=
  ⟨h.regs.frame f, h.arrays.keep b fun j hi _ => f j (high_out hi)⟩

/-- Scratch and every cell from the first free word onward may be dirty.
The caller does not have to initialize any of the computed ports. -/
theorem Input.dirty (h : Input q a k m) (b : Layout q a)
    (same : ∀ j, j < a.free → (j = 221 ∨ 223 ≤ j ∧ j ≤ 230 ∨ j = 251 ∨ j = 252 ∨
      j = 254 ∨ 256 < j) → u j = m j) : Input q a k u := by
  have high := b.free
  refine ⟨?_, h.arrays.keep b fun j hi lo => same j lo (by omega)⟩
  constructor
  all_goals rw [same _ (by omega) (by decide)]
  all_goals first | exact h.regs.children | exact h.regs.sums | exact h.regs.table
                  | exact h.regs.rank | exact h.regs.orig | exact h.regs.free
                  | exact h.regs.rows | exact h.regs.mat | exact h.regs.batch
                  | exact h.regs.cut | exact h.regs.pairs | exact h.regs.stride

/-- The full nonempty batch entry, obtained from one arithmetic return. -/
theorem ready (ar : Arrays q a u) (o : (params q a k).Output (mass q) u) (pc : ℕ) :
    (job q a k pc).Input u := by
  have tape := o.tape
  have vec := o.vec
  have dst := o.dest
  simp only [Params.dst,Params.vec,length_eq] at tape vec dst
  refine ⟨o.count,⟨tape,⟨?_,o.table,?_,?_,ar.shared.cumulative,ar.shared.records,ar.rows,ar.pairs⟩,
    ar.matrix,o.mat,dst⟩⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.sums,o.children,o.tries,o.src,o.zero⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.rank,o.rows,vec,o.regs.cut,o.regs.pairs⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.regs.stride,o.precision⟩

/-- The prelude is deterministic. Its postcondition works at any batch site. -/
theorem runs (hq : 0 < q.Q) (b : Layout q a) (h : Input q a k m) :
    let x := params q a k
    Runs (x.W (mass q)) text m (ticks (mass q)) writes (fun u =>
      Input q a k u ∧ x.Output (mass q) u ∧ ∀ pc, (job q a k pc).Input u) := by
  apply (Params.runs (b.fit k) q.pos (mass_pos hq) h.regs h.arrays.shared.cumulative).result
  intro u f out
  have kept := h.frame b f
  exact ⟨kept,out,ready kept.arrays out⟩

#print axioms input_iff
#print axioms Input.frame
#print axioms Input.dirty
#print axioms ready
#print axioms runs

end CVPRelease.LeafPorts
