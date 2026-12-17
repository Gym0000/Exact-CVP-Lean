import ExactCVP.ReleasePickRowPlaced

/-! A single returning fragment for both parts of the leaf. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)
variable {d r D k H Y : ℕ} {a : Bases} {W : Window} {m u : Memory} {x : Leaf d r D k}

/-- The additional numerical hypotheses used only by the reverse call. -/
def Chart (x : Leaf d r D k) (H : ℕ) : Prop :=
  Fields (levelMatrix x.A x.M x.J) x.hk x.t (levelWidthSq x.A x.M x.J x.hk x.V) H

def Leaf.joinedWindow (x : Leaf d r D k) (a : Bases) (H Y : ℕ) :=
  x.window a (joinedWidth (15*d+r) x.xs.length x.p H Y)

def Leaf.joinedCost (x : Leaf d r D k) (H Y : ℕ) :=
  x.cost + ReverseRAM.ticks (15*d+r) k H Y x.p

theorem joined_bound (hv : 0 < x.V) (H Y : ℕ) :
    x.joinedCost H Y ≤ joinedSteps (15*d+r) x.p x.xs.length.size H Y :=
  Nat.add_le_add (cost_le hv) (ReverseRAM.ticks_le x.hk H Y x.p)

/-- Memory that can be shared across calls. No register assumptions. -/
structure Shared (x : Leaf d r D k) (a : Bases) (m : Memory) : Prop where
  sums : Cumulative x.tab a.sums m
  records : WordsAt m a.table (x.xs.flatMap vw)
  tags : Pilot.B.Tagged m a.src (List.ofFn x.tape)
  rows : WordsAt m a.rows x.problem.rows
  widths : WordsAt m a.qs x.problem.widths

theorem Input.shared (h : Input x a m) : Shared x a m := by
  obtain ⟨arr,tags⟩ := input_iff.mp h
  exact ⟨arr.sums,arr.records,tags,arr.rows,arr.pairs⟩

theorem flat_length {l : ℕ} (xs : List (Fin l → ℤ)) :
    (xs.flatMap vw).length = xs.length * l := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      show (vw v).length = l from List.length_ofFn, Nat.add_comm]

theorem Shared.frame (h : Shared x a m) (b : Separated x a)
    (f : SameOutside (joinedWrites a.vec (15*d+r) k) m u) : Shared x a u := by
  have retain {l addr len : ℕ} (high : 256 < addr)
      (sep : Disjoint (rg a.vec (15*d+r)) (rg addr len)) (hl : l < len) : u (addr+l) = m (addr+l) := by
    have away : addr+l ∉ rg a.vec (15*d+r) := fun ha =>
      Finset.disjoint_left.mp sep ha (mem_rg.mpr ⟨by omega,by omega⟩)
    rw [mem_rg] at away
    exact joined_kept f (by omega) x.hk (by omega)
  refine ⟨fun i => (retain b.sumsHigh b.sumsApart i.isLt).trans (h.sums i),
    fun j => (retain b.tableHigh b.tableApart (j.isLt.trans_eq (flat_length x.xs))).trans (h.records j),
    ?_, fun j => (retain b.rowsHigh b.rowsApart (j.isLt.trans_eq x.problem.rows_length)).trans (h.rows j),
    fun j => (retain b.qsHigh b.qsApart (j.isLt.trans_eq x.problem.widths_length)).trans (h.widths j)⟩
  apply Draw.tagged_ofFn_iff.mpr
  intro i
  exact (retain (lt_trans (by decide) b.srcHigh) b.tapeApart i.isLt).trans
    (Draw.tagged_ofFn_iff.mp h.tags i)

/-- The reverse call preserves the row number, exhaustion bit, cumulative
total and tape base, even though it consumes its own counter and row pointer. -/
structure Joined (x : Leaf d r D k) (a : Bases) (H Y : ℕ) (m : Memory) : Prop where
  result : ReverseRAM.Result x.problem (x.reverse a) H Y m
  shared : Shared x a m
  index : m 215 = (x.batch.index.val : ℤ)
  flag : m 216 = (x.batch.failure.toNat : ℤ)
  total : m 204 = (Suffix.total x.tab : ℤ)
  cursor : m 253 = ((a.src + x.batch.first : ℕ) : ℤ)

theorem finish {v : Memory} (b : Separated x a) (out : Handoff x a u)
    (fr : SameOutside (ReverseRAM.writes a.vec k) u v)
    (rev : ReverseRAM.Result x.problem (x.reverse a) H Y v) : Joined x a H Y v := by
  have keep (l : ℕ) (ok : l = 204 ∨ l = 215 ∨ l = 216 ∨ l = 253) : v l = u l := by
    have hi := b.vecHigh
    apply fr
    simp only [ReverseRAM.writes, ReverseRAM.bankWrites, CenterRAM.callWrites,
      Finset.mem_union, CenterRAM.mem_writes, ScalarLoop.mem_writes,
      Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  exact ⟨rev, out.input.shared.frame b (fr.mono Finset.subset_union_right),
    (keep 215 (by decide)).trans out.index, (keep 216 (by decide)).trans out.flag,
    (keep 204 (by decide)).trans out.saved, (keep 253 (by decide)).trans out.cursor⟩

/-- The endpoint of the first execution supplies every precondition on memory
for the second. In particular the copy cannot be replaced by a logical input. -/
theorem stages (b : Separated x a) (hv : 0 < x.V) (hy : x.Small Y)
    (hp : 1 ≤ x.p) (fields : Chart x H) (h : Input x a m) :
    let w := x.joinedWindow a H Y
    ∃ u, Ticket.Path w (writes a.vec (15*d+r) k) pickAndCopy m u x.batch.ticks (x.batch.reads a) ∧
      Handoff x a u ∧ Runs w ReverseRAM.text u (ReverseRAM.ticks (15*d+r) k H Y x.p)
        (ReverseRAM.writes a.vec k) (Joined x a H Y) := by
  intro w
  obtain ⟨u, path, out⟩ := handoff_path b hv hy
    (le_max_left _ (ReverseRAM.width (15*d+r) H Y x.p)) h
  have layout : ReverseRAM.Layout w (x.reverse a) (15*d+r) k x.w x.p H Y :=
    reverse_layout b (le_max_right ..)
  refine ⟨u, path, out, ?_⟩
  exact (ReverseRAM.runs layout (x.reverse_bounds hp hy fields) out.reverse).result
    (fun _ fr rev => finish b out fr rev)

theorem joined_runs (b : Separated x a) (hv : 0 < x.V) (hy : x.Small Y)
    (hp : 1 ≤ x.p) (fields : Chart x H) (h : Input x a m) :
    Runs (x.joinedWindow a H Y) text m (x.joinedCost H Y)
      (joinedWrites a.vec (15*d+r) k) (Joined x a H Y) := by
  obtain ⟨_,path,_,v,fuel,g,limit,out,frame,pre⟩ := stages b hv hy hp fields h
  exact ⟨v,_,path.steps.seq g,Nat.add_le_add (ticks_le x.batch) limit,out,
    path.frame.union_trans frame,prefixIn_seq path.steps path.prefixIn pre⟩

end CVPRelease.PickRow
