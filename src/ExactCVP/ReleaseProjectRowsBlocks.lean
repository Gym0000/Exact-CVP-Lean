import ExactCVP.ReleaseProjectRowsCode

/-! # Charged register transfers around the two library calls -/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open GramRebase (projected scale)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

variable {a : Bases} {c : Schedule} {L m n k w : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {u v : Memory} {W : Window}
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

/-- The five input words come from the flag header alone. In particular
the destination is set to the old frontier, independent of old scratch. -/
theorem cut_setup (lay : GramRAM.GramLayout W a.free a.cols m n)
    (header : Header c L m n D a k v) (data : GramRAM.Packed v a.cols X y) (hk : k ≤ n) :
    ∃ u, ExactRun W (block cutOps) v u 5 cutRegs ∧ CutGram.CutInput a.free a.cols X y k u := by
  have room := lay.room
  have hp := lay.pEnd
  have hq := lay.qEnd
  have hc := lay.qLow
  rw [Nat.succ_mul] at hp
  have dim : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wp : addressBits a.free ≤ (W.env 0).width := address_word (i := a.free) (by omega)
  have wq : addressBits a.cols ≤ (W.env 0).width := address_word (i := a.cols) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wk : addressBits k ≤ (W.env 0).width := address_word (hk.trans lay.count)
  have safe : safeBlock W cutOps v := by
    simp [cutOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, header.zero, header.rows, header.next,
      header.cols, header.rank, header.index, dim, wp, wq, wn, wk]
    omega
  have wr : writesIn cutRegs cutOps v := by
    simp [cutOps, writesIn, cutRegs, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock cutOps safe wr
  refine ⟨_, path, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  case refine_5 =>
    intro j hj i
    exact (path.frame _ (by simp only [cutRegs, Finset.mem_insert, Finset.mem_singleton]
                            omega)).trans (data j hj i)
  all_goals
    simp [cutOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, header.zero,
      header.rows, header.next, header.cols, header.rank, header.index]

/-- View the unfrozen physical columns as a rectangular transpose input. -/
def suffix (X : Data m n) (y : Column m) (k : ℕ) : Split.IntTable (n-k) m :=
  fun j i => projected X y k i j

/-- Only the leading r target entries are read by the auxiliary vector copy. -/
def trailer (X : Data m n) (y : Column m) (k : ℕ) (hn : n ≤ m) : Fin (n-k) → ℤ :=
  fun i => (GramCore.run X y k).target ⟨i.val, lt_of_lt_of_le i.isLt
    ((Nat.sub_le n k).trans hn)⟩

theorem suffix_source (hp : 257 < a.free) (hk : k ≤ n) (hn : n ≤ m)
    (snap : GramRAM.Snapshot a.free a.cols X y (GramCore.run X y k) k v)
    (fr : SameOutside suffixRegs v u) (args : ColumnRAM.Args (source a m k) (n-k) m u) :
    ColumnRAM.Source (source a m k) (suffix X y k) (trailer X y k hn) u := by
  have keep (i : ℕ) (hi : a.free ≤ i) : u i = v i :=
    fr i (by simp only [suffixRegs, Finset.mem_insert, Finset.mem_singleton]
             omega)
  refine ⟨args, ?_, ?_⟩
  · intro j i
    rw [source, keep _ (by omega), Nat.add_assoc a.free, ← Nat.add_mul]
    exact snap.ys.col (Pick.offset k j) i
  · intro i
    rw [source_end a m hk, keep _ (by omega)]
    exact snap.ys.target ⟨i.val, lt_of_lt_of_le i.isLt ((Nat.sub_le n k).trans hn)⟩

/-- The suffix pointer and count are the physical return values of the
cut. No recomputation of a projection or a denominator is needed. -/
theorem suffix_setup (lay : GramRAM.GramLayout W a.free a.cols m n)
    (hk : k ≤ n) (hn : n ≤ m) (done : CutGram.Computed a.free a.cols w X y k v)
    (zero : v 255 = 0) (den : v 243 = D) (denBits : bits D ≤ w)
    (wide : 3 * GramActual.field m n w ≤ W.width) :
    ∃ u, ExactRun W (block suffixOps) v u 4 suffixRegs ∧
      ColumnRAM.Source (source a m k) (suffix X y k) (trailer X y k hn) u ∧
      u 235 = scale X y D k := by
  have s := done.final
  have room := lay.room
  have bound := lay.pEnd
  rw [Nat.succ_mul] at bound
  have off := Nat.mul_le_mul_right m hk
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wr : addressBits (n-k) ≤ (W.env 0).width := address_word ((Nat.sub_le n k).trans lay.count)
  have wp : bits ((a.free : ℤ)+k*m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (i := a.free+k*m) (by omega)
  have wd := denBits.trans (CutGram.input_width wide)
  have we := done.magnitude.1.trans ((show GramActual.field m n w ≤ W.width by omega).trans
    (ColumnRAM.env_width W))
  have safe : safeBlock W suffixOps v := by
    simp [suffixOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, den, s.dim, s.pivot, s.count, s.denom,
      wd, we, wm, wr, wp]
    omega
  have writesOK : writesIn suffixRegs suffixOps v := by
    simp [suffixOps, writesIn, suffixRegs, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock suffixOps safe writesOK
  refine ⟨_, path, suffix_source lay.pLow hk hn s path.frame ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [suffixOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      source, scale, zero, den, s.dim, s.count, s.pivot, s.denom]

/-- The row-major input and the five words for the next consumer. -/
structure Output (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (u : Memory) : Prop where
  rows : u 230 = (m : ℤ)
  cols : u 231 = ((n-k : ℕ) : ℤ)
  base : u 232 = (q a m n k : ℤ)
  denom : u 235 = scale X y D k
  next : u 239 = (frontier a m n k : ℤ)
  table : Edge.TableAt u (q a m n k) (projected X y k)

/-- Copy the returned transpose pointers without touching the scale or data. -/
theorem export_exact (lay : ColumnRAM.Layout W (source a m k) (n-k) m)
    (dim : m ≤ W.hi) (hn : n ≤ m)
    (cache : ColumnRAM.Cached (source a m k) (q a m n k) (suffix X y k) (trailer X y k hn) v)
    (zero : v 255 = 0) (prod : v 235 = scale X y D k) :
    ∃ u, ExactRun W (block exportOps) v u 4 exportRegs ∧ Output a X y D k u := by
  have args := cache.original.args
  have ptr := cache.pointers
  have room := lay.room
  have stop := lay.stop
  have hp := lay.high
  have wm : addressBits m ≤ (W.env 0).width := address_word dim
  have wr : addressBits (n-k) ≤ (W.env 0).width :=
    address_word ((Nat.sub_le n k).trans (hn.trans dim))
  have wq : addressBits (q a m n k) ≤ (W.env 0).width :=
    address_word (i := q a m n k) (by unfold q words; omega)
  have wf : bits ((q a m n k : ℤ) + (↑(n-k : ℕ)*m+↑(n-k : ℕ))) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word stop
  have safe : safeBlock W exportOps v := by
    simp [exportOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, args.cols, args.rows, ptr.columns, ptr.next,
      wm, wr, wq, wf]
    omega
  have wrs : writesIn exportRegs exportOps v := by
    simp [exportOps, writesIn, exportRegs, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock exportOps safe wrs
  refine ⟨_, path, ?_, ?_, ?_, (path.frame _ (by decide)).trans prod, ?_, ?_⟩
  case refine_5 =>
    intro i j
    have high : 257 < q a m n k := hp.trans_le (Nat.le_add_right ..)
    exact (path.frame _ (by simp only [exportRegs, Finset.mem_insert, Finset.mem_singleton]
                            omega)).trans (cache.columns i j)
  all_goals
    simp [exportOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, frontier, words,
      zero, args.cols, args.rows, ptr.columns, ptr.next]

#print axioms cut_setup
#print axioms suffix_source
#print axioms suffix_setup
#print axioms export_exact
end CVPRelease.ProjectRows
