import ExactCVP.ReleaseScoreRAMDot

/-! # Scalar ABI, row addressing, and initialization of both counters -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

variable {W : Window} {s y : Memory} {p q r m n w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {z : Fin n → ℤ}

/-- All upper ends are exclusive. Input buffers may overlap. -/
structure Layout (W : Window) (p q r m n : ℕ) : Prop where
  xHigh : 258 ≤ p
  vHigh : 258 ≤ q
  zHigh : 258 ≤ r
  xEnd : p + m*n ≤ W.hi
  vEnd : q + m ≤ W.hi
  zEnd : r + n ≤ W.hi

theorem Layout.room (h : Layout W p q r m n) : 256 < W.hi := by
  have := h.vHigh
  have := h.vEnd
  omega

theorem Layout.row (h : Layout W p q r m n) (i : Fin m) :
    Edge.RowLayout W (p+i.val*n) r n := by
  have := h.xHigh
  have := h.zHigh
  refine ⟨by omega, by omega, ?_, h.zEnd⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) p).trans h.xEnd

structure Args (p q r m n : ℕ) (s : Memory) : Prop where
  rows : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (p : ℤ)
  target : s 213 = (q : ℤ)
  coeff : s 214 = (r : ℤ)

/-- All registers and resident words required at scalar entry. -/
structure ScoreInput (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ)
    (s : Memory) : Prop where
  args : Args p q r m n s
  xs : TableAt s p X
  vs : RowAt s q v
  zs : RowAt s r z

theorem ScoreInput.keep (h : ScoreInput p q r X v z s) (lay : Layout W p q r m n)
    (fr : SameOutside scoreWrites s y) : ScoreInput p q r X v z y := by
  have := lay.xHigh
  have := lay.vHigh
  have := lay.zHigh
  refine ⟨⟨(fr 210 (by decide)).trans h.args.rows, (fr 211 (by decide)).trans h.args.cols,
    (fr 212 (by decide)).trans h.args.matrix, (fr 213 (by decide)).trans h.args.target,
    (fr 214 (by decide)).trans h.args.coeff⟩, ?_, ?_, ?_⟩
  · exact fun i j => (fr _ (by rw [mem_scoreWrites]; omega)).trans (h.xs i j)
  · exact fun i => (fr _ (by rw [mem_scoreWrites]; omega)).trans (h.vs i)
  · exact fun i => (fr _ (by rw [mem_scoreWrites]; omega)).trans (h.zs i)

/-- The core addresses z via 28. In the table loop register 214 continues
to point at the first candidate, even when 28 points to a later row. -/
structure Ready (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ)
    (s : Memory) : Prop where
  rows : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (p : ℤ)
  target : s 213 = (q : ℤ)
  one : s 25 = 1
  ptr : s 28 = (r : ℤ)
  xs : TableAt s p X
  vs : RowAt s q v
  zs : RowAt s r z

theorem Ready.keep (h : Ready p q r X v z s) (lay : Layout W p q r m n)
    (fr : SameOutside coreWrites s y) : Ready p q r X v z y := by
  have := lay.xHigh
  have := lay.vHigh
  have := lay.zHigh
  refine ⟨(fr 210 (by decide)).trans h.rows, (fr 211 (by decide)).trans h.cols,
    (fr 212 (by decide)).trans h.matrix, (fr 213 (by decide)).trans h.target,
    (fr 25 (by decide)).trans h.one, (fr 28 (by decide)).trans h.ptr, ?_, ?_, ?_⟩
  · exact fun i j => (fr _ (by rw [mem_coreWrites]; omega)).trans (h.xs i j)
  · exact fun i => (fr _ (by rw [mem_coreWrites]; omega)).trans (h.vs i)
  · exact fun i => (fr _ (by rw [mem_coreWrites]; omega)).trans (h.zs i)

structure RowLive (n k : ℕ) (a : ℤ) (s : Memory) : Prop where
  stride : s 202 = (n : ℤ)
  count : s 26 = (k : ℤ)
  sum : s 220 = a

def RowInv (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ)
    (k : ℕ) (s : Memory) : Prop :=
  Ready p q r X v z s ∧ RowLive n k (tailSum (square X v z) k) s

theorem RowInv.control {k : ℕ} (h : RowInv p q r X v z k s) (lay : Layout W p q r m n) :
    RowInv p q r X v z k (s.update ctl 1) := by
  have ctrl : ctl ∈ coreWrites := by decide
  refine ⟨h.1.keep lay ((SameOutside.refl coreWrites s).update ctrl 1), ?_⟩
  have eq : ctl = 256 := rfl
  constructor <;> simp [eq, Finsupp.update_apply, h.2.stride, h.2.count, h.2.sum]

theorem single_exact (lay : Layout W p q r m n) (h : ScoreInput p q r X v z s) :
    ∃ a, Traced W (block singleOps) s a 2 scoreWrites [none,none] ∧ Ready p q r X v z a := by
  have room := lay.room
  have := lay.zEnd
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W singleOps s := by
    simp [singleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.args.coeff, wr, one]
    omega
  have writes : writesIn scoreWrites singleOps s := by
    simp [singleOps, writesIn, Named.Op.lower, Op.writeAddress, mem_scoreWrites]
  have path := ExactRun.ofBlock singleOps safe writes
  have mid := h.keep lay path.frame
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [singleOps, Named.Op.lower]) rfl⟩,
    mid.args.rows, mid.args.cols, mid.args.matrix, mid.args.target, ?_, ?_, mid.xs, mid.vs,
    mid.zs⟩ <;>
    simp [singleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.args.coeff]

theorem start_exact (lay : Layout W p q r m n) (h : Ready p q r X v z s) :
    ∃ a, Traced W (block startOps) s a 3 coreWrites [none,none,none] ∧ RowInv p q r X v z m a := by
  have room := lay.room
  have wm : addressBits m ≤ (W.env 0).width := address_word ((Nat.le_add_left ..).trans lay.vEnd)
  have wn : addressBits n ≤ (W.env 0).width := address_word ((Nat.le_add_left ..).trans lay.zEnd)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.rows, h.cols, h.one, wm, wn, one]
    omega
  have writes : writesIn coreWrites startOps s := by
    simp [startOps, writesIn, Named.Op.lower, Op.writeAddress, mem_coreWrites]
  have path := ExactRun.ofBlock startOps safe writes
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl⟩,
    h.keep lay path.frame, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    h.rows, h.cols, h.one, tail_start]

theorem row_address (i : Fin m) (lay : Layout W p q r m n) (h : RowInv p q r X v z (i.val+1) s) :
    ∃ a, Traced W (block rowOps) s a 3 coreWrites [none,none,none] ∧
      RowLive n i.val (tailSum (square X v z) (i.val+1)) a ∧
      Edge.EdgeInput (p+i.val*n) r (X i) z a := by
  have room := lay.room
  have := (lay.row i).pEnd
  have := lay.vEnd
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wo : bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W rowOps s := by
    simp [rowOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.1.matrix, h.2.count, h.2.stride, h.1.one, wp, wn,
      wi, wc, wo, one]
    omega
  have writes : writesIn coreWrites rowOps s := by
    simp [rowOps, writesIn, Named.Op.lower, Op.writeAddress, mem_coreWrites]
  have path := ExactRun.ofBlock rowOps safe writes
  have mid := h.1.keep lay path.frame
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [rowOps, Named.Op.lower]) rfl⟩,
    ⟨?_, ?_, ?_⟩, ?_, mid.ptr, ?_, mid.xs i, mid.zs⟩ <;>
    simp [rowOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.1.matrix,
      h.2.count, h.2.stride, h.1.one, h.2.sum]

end CVPRelease.ScoreRAM
