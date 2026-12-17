import ExactCVP.ReleaseEndLeafCode

/-! # The two writable high intervals and the read-only caller data -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}

/-- The reader writes the temporary vector. The multiply writes the final
coefficients. Each interval is separate from every live input and from the
other interval. The high read-only arrays can be placed in any order. -/
structure Layout (c : Prepared d r D k) (a : Bases) (p dst : ℕ) : Prop where
  reader : PickRow.Separated c.leaf a
  output : PickRow.Separated c.leaf { a with vec := dst }
  matrixHigh : 256 < p
  matrixTmp : Disjoint (rg a.vec (15*d+r)) (rg p ((15*d+r)*(15*d+r)))
  matrixOut : Disjoint (rg dst (15*d+r)) (rg p ((15*d+r)*(15*d+r)))
  tmpOut : Disjoint (rg a.vec (15*d+r)) (rg dst (15*d+r))

/-- The shear is the full row-major signed matrix, with no supplied
selected suffix, reverse answer or output flag. -/
structure Input (c : Prepared d r D k) (a : Bases) (p dst : ℕ) (m : Memory) : Prop where
  arrays : PickRow.Arrays c.leaf a m
  tape : Pilot.B.Tagged m a.src (List.ofFn c.tape)
  matrix : WordsAt m p (zm (Shear.T c.M c.J))
  matPtr : m 218 = (p : ℤ)
  destPtr : m 219 = (dst : ℤ)

/-- The reusable part, valid during execution as well as at the exit. -/
structure Resident (c : Prepared d r D k) (a : Bases) (p dst : ℕ) (m : Memory) : Prop where
  shared : PickRow.Shared c.leaf a m
  tape : Pilot.B.Tagged m a.src (List.ofFn c.tape)
  matrix : WordsAt m p (zm (Shear.T c.M c.J))
  matPtr : m 218 = (p : ℤ)
  destPtr : m 219 = (dst : ℤ)

theorem Input.resident (h : Input c a p dst m) : Resident c a p dst m :=
  ⟨(c.input h.arrays h.tape).shared, h.tape, h.matrix, h.matPtr, h.destPtr⟩

/-- Every high address outside the two vectors is protected, including
addresses beyond the window and arrays that are never inspected. -/
theorem kept {j n : ℕ} (fr : SameOutside (writes a dst n k) m u) (hk : k ≤ n)
    (high : 256 < j) (tmp : j ∉ rg a.vec n) (out : j ∉ rg dst n) : u j = m j := by
  apply fr
  rw [writes, Finset.mem_union, tailWrites, Finset.mem_union, regs, mem_rg, MatVec.mem_writes]
  have bank : j ∉ ReverseRAM.bankWrites := fun h => by have := ReverseRAM.bank_bound h; omega
  simp only [PickRow.joinedWrites, Finset.mem_union, PickRow.mem_writes, PickTicket.mem_writes,
    ReverseRAM.writes, mem_rg, bank, false_or]
  rw [mem_rg] at tmp out
  omega

theorem protected_ptr {j n : ℕ} (fr : SameOutside (writes a dst n k) m u)
    (hv : 256 < a.vec) (hd : 256 < dst) (reg : j = 218 ∨ j = 219) : u j = m j := by
  apply fr
  have bank : j ∉ ReverseRAM.bankWrites := by
    simp only [ReverseRAM.bankWrites, CenterRAM.callWrites, Finset.mem_union, CenterRAM.mem_writes,
      ScalarLoop.mem_writes, Finset.mem_insert, Finset.mem_singleton]
    omega
  simp only [writes, tailWrites, regs, PickRow.joinedWrites, Finset.mem_union, PickRow.mem_writes,
    PickTicket.mem_writes, ReverseRAM.writes, mem_rg, bank, false_or, MatVec.mem_writes]
  omega

/-- For example, a projection array can remain live across arbitrarily
many leaves with different tapes. Its contents and width are unrestricted. -/
structure Protected (a : Bases) (dst n base len : ℕ) : Prop where
  high : 256 < base
  tmp : Disjoint (rg a.vec n) (rg base len)
  out : Disjoint (rg dst n) (rg base len)

theorem Protected.cell {n base len j : ℕ} (b : Protected a dst n base len)
    (fr : SameOutside (writes a dst n k) m u) (hk : k ≤ n) (hj : j < len) :
    u (base+j) = m (base+j) := by
  have h : base+j ∈ rg base len := mem_rg.mpr ⟨by omega, by omega⟩
  exact kept fr hk (b.high.trans_le (Nat.le_add_right ..))
    (Finset.disjoint_right.mp b.tmp h) (Finset.disjoint_right.mp b.out h)

theorem Protected.words {n base : ℕ} {xs : List ℤ} (b : Protected a dst n base xs.length)
    (fr : SameOutside (writes a dst n k) m u) (hk : k ≤ n) (h : WordsAt m base xs) :
    WordsAt u base xs := fun j => (b.cell fr hk j.isLt).trans (h j)

theorem Resident.frame (h : Resident c a p dst m) (b : Layout c a p dst)
    (fr : SameOutside (writes a dst (15*d+r) k) m u) : Resident c a p dst u := by
  let x := c.leaf
  have mat : Protected a dst (15*d+r) p (zm (Shear.T c.M c.J)).length := by
    rw [ShearRAM.matrix_length]
    exact ⟨b.matrixHigh,b.matrixTmp,b.matrixOut⟩
  have ptr {j : ℕ} := protected_ptr (j := j) fr b.reader.vecHigh b.output.vecHigh
  have sums : Protected a dst (15*d+r) a.sums x.xs.length :=
    ⟨b.reader.sumsHigh, b.reader.sumsApart, b.output.sumsApart⟩
  have rows : Protected a dst (15*d+r) a.rows x.problem.rows.length := by
    rw [x.problem.rows_length]
    exact ⟨b.reader.rowsHigh,b.reader.rowsApart,b.output.rowsApart⟩
  have pairs : Protected a dst (15*d+r) a.qs x.problem.widths.length := by
    rw [x.problem.widths_length]
    exact ⟨b.reader.qsHigh,b.reader.qsApart,b.output.qsApart⟩
  have records : Protected a dst (15*d+r) a.table (x.xs.flatMap vw).length := by
    rw [PickRow.flat_length]
    exact ⟨b.reader.tableHigh,b.reader.tableApart,b.output.tableApart⟩
  have src : Protected a dst (15*d+r) a.src x.length :=
    ⟨lt_trans (by decide) b.reader.srcHigh,b.reader.tapeApart,b.output.tapeApart⟩
  have tags : Pilot.B.Tagged u a.src (List.ofFn c.leaf.tape) :=
    Draw.tagged_ofFn_iff.mpr fun j => (src.cell fr c.hk j.isLt).trans
      (Draw.tagged_ofFn_iff.mp h.shared.tags j)
  exact ⟨⟨fun i => (sums.cell fr c.hk i.isLt).trans (h.shared.sums i),
    records.words fr c.hk h.shared.records, tags, rows.words fr c.hk h.shared.rows,
    pairs.words fr c.hk h.shared.widths⟩, by rw [← c.tape_eq]; exact tags,
    mat.words fr c.hk h.matrix, (ptr (.inl rfl)).trans h.matPtr, (ptr (.inr rfl)).trans h.destPtr⟩

/-- A complete projection cache (including the original T) stays in place. -/
theorem cache_frame {q : ShearRAM.Pointers} {C : LevelReuse.Cache (15*d+r)}
    (b : Layout c a q.matrix dst)
    (lines : Protected a dst (15*d+r) q.line ((15*d+r)*(15*d+r)))
    (targets : Protected a dst (15*d+r) q.target (15*d+r))
    (fr : SameOutside (writes a dst (15*d+r) k) m u)
    (h : ShearRAM.CacheAt q C (Shear.T c.M c.J) m) :
    ShearRAM.CacheAt q C (Shear.T c.M c.J) u := by
  have mat : Protected a dst (15*d+r) q.matrix ((15*d+r)*(15*d+r)) :=
    ⟨b.matrixHigh,b.matrixTmp,b.matrixOut⟩
  exact ⟨Protected.words (by
      change Protected a dst (15*d+r) q.line (zm (Matrix.of C.entries)).length
      rw [ShearRAM.matrix_length]
      exact lines) fr c.hk h.lines,
    Protected.words (by rw [vw, List.length_ofFn]; exact targets) fr c.hk h.targets,
    Protected.words (by rw [ShearRAM.matrix_length]; exact mat) fr c.hk h.matrix⟩

#print axioms kept
#print axioms protected_ptr
#print axioms Resident.frame
#print axioms cache_frame

end CVPRelease.EndLeaf
