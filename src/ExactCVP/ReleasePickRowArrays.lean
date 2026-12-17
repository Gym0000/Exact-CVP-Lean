import ExactCVP.ReleasePickRowHandoff

/-! A flat-array interface, including the cumulative words produced by WeighAll. -/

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

theorem records_iff {len : ℕ} (base : ℕ) (xs : List (Fin len → ℤ)) :
    WordsAt m base (xs.flatMap vw) ↔
      ∀ i, WordsAt m (rowBase base len i) (vw (xs.get i)) := by
  induction xs generalizing base with
  | nil => simp
  | cons v xs ih =>
    rw [List.flatMap_cons, ReverseRAM.array_append, show (vw v).length = len from List.length_ofFn,
      ih]
    have addr (i : Fin xs.length) : rowBase base len i.succ = rowBase (base+len) len i := by
      rw [rowBase, rowBase, Fin.val_succ, Nat.succ_mul]
      omega
    constructor
    · rintro ⟨head,tail⟩ i
      cases i using Fin.cases with
      | zero => simpa [rowBase] using head
      | succ j => rw [addr]; exact tail j
    · intro h
      refine ⟨by simpa [rowBase] using h 0, fun i => ?_⟩
      rw [← addr]
      exact h i.succ

/-- Exactly the inclusive sums returned by the preprocessing contract. -/
def Cumulative {N : ℕ} (tab : Suffix.Table N) (base : ℕ) (m : Memory) : Prop :=
  ∀ i : Fin N, m (base+i.val) = (((WeighAll.weights tab).take (i.val+1)).sum : ℤ)

theorem cumulative_iff {N base : ℕ} (tab : Suffix.Table N) :
    Cumulative tab base m ↔
      ∀ i : Fin N, m (base+i.val) = (Weights.cumulative (Suffix.lookup tab) i : ℤ) := by
  simp only [Cumulative, ← Lookup.mass_through, Prefix.mass, WeighAll.weights]

/-- The caller may install descriptors after the builder returns. Only the
inclusive cells need to survive. Neither register 25 nor the weights are used. -/
theorem of_weighAll {N src weights base b : ℕ} {v : Fin N → WeighAll.Fraction}
    {pos : 0 < N} {Q : WeighAll.Fraction}
    (built : WeighAll.FullResult src weights base b v pos Q m)
    (keep : ∀ i : Fin N, u (base+i.val) = m (base+i.val)) :
    Cumulative (IntegerTable.build (WeighAll.values v) pos Q.value b) base u :=
  fun i => (keep i).trans (built.cell i)

/-- Flat register and array views, apart from the tagged tape itself.
The reverse row and width arrays are functions only of the chart data. -/
structure Arrays (x : Leaf d r D k) (a : Bases) (m : Memory) : Prop where
  pick : WordsAt m 210 [a.sums,x.xs.length,(x.p+2 : ℕ),a.src,0]
  tablePtr : m 217 = (a.table : ℤ)
  reverse : WordsAt m 248 [(15*d+r : ℕ),a.rows,a.vec,k,a.qs]
  tail : WordsAt m 254 [tapeBound x.w x.p,x.p]
  sums : Cumulative x.tab a.sums m
  records : WordsAt m a.table (x.xs.flatMap vw)
  rows : WordsAt m a.rows x.problem.rows
  pairs : WordsAt m a.qs x.problem.widths

theorem input_iff :
    Input x a m ↔ Arrays x a m ∧ Pilot.B.Tagged m a.src (List.ofFn x.tape) := by
  constructor
  · intro h
    refine ⟨⟨?_, h.tablePtr, ?_, ?_, (cumulative_iff x.tab).mpr h.cells,
      (records_iff a.table x.xs).mpr h.records,
      (ReverseRAM.rows_iff (x := x.problem) (a := x.reverse a) (m := m)).mpr h.row,
      (ReverseRAM.widths_iff (x := x.problem) (a := x.reverse a) (m := m)).mpr h.pairs⟩, h.tags⟩
    · simp only [wordsAt_cons, wordsAt_nil, and_true]
      exact ⟨h.ptr, h.len, h.attempts, h.start, h.zero⟩
    · simp only [wordsAt_cons, wordsAt_nil, and_true]
      exact ⟨h.dim, h.rowPtr, h.vecPtr, h.cut, h.qsPtr⟩
    · simp only [wordsAt_cons, wordsAt_nil, and_true]
      exact ⟨h.stride,h.prec⟩
  · rintro ⟨arr,tags⟩
    obtain ⟨pick,tab,rev,tail,cum,records,rows,pairs⟩ := arr
    simp only [wordsAt_cons, wordsAt_nil, and_true] at pick rev tail
    obtain ⟨ptr,len,count,start,zero⟩ := pick
    obtain ⟨dim,row,vec,cut,qs⟩ := rev
    refine ⟨⟨⟨tab, dim, vec, cut⟩, ⟨ptr,len,(cumulative_iff x.tab).mp cum⟩,
      count,start,zero,tags,(records_iff a.table x.xs).mp records⟩,row,qs,tail.1,tail.2,?_,
      (ReverseRAM.widths_iff (x := x.problem) (a := x.reverse a) (m := m)).mp pairs⟩
    intro i
    have h := (ReverseRAM.rows_iff (x := x.problem) (a := x.reverse a) (m := m)).mp rows i
    rw [x.problem.row_eq] at h
    exact h

end CVPRelease.PickRow
