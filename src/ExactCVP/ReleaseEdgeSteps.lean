import ExactCVP.ReleaseEdgeTrace

/-! # Physical scalar blocks and their live registers -/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {m u : Memory} {p q d w : ℕ} {x y : Fin d → ℤ}

/-- A row may end exactly at the exclusive upper bound. Rows may overlap. -/
structure RowLayout (W : Window) (p q d : ℕ) : Prop where
  pHigh : 256 < p
  qHigh : 256 < q
  pEnd : p + d ≤ W.hi
  qEnd : q + d ≤ W.hi

theorem RowLayout.room (lay : RowLayout W p q d) : 256 < W.hi :=
  lay.pHigh.trans_le ((Nat.le_add_right ..).trans lay.pEnd)

/-- A contiguous row of signed integer words. -/
def RowAt (m : Memory) (p : ℕ) (x : Fin d → ℤ) : Prop := ∀ i, m (p + i.val) = x i

theorem rowAt_iff_words : RowAt m p x ↔ WordsAt m p (List.ofFn x) := by
  constructor
  · intro h i
    simpa [List.get_eq_getElem] using h ⟨i.val, by simpa using i.isLt⟩
  · intro h i
    simpa using wordsAt_get h i.val (by simp)

/-- The entire entry interface for a scalar call. -/
structure EdgeInput (p q : ℕ) (x y : Fin d → ℤ) (m : Memory) : Prop where
  left : m 27 = (p : ℤ)
  right : m 28 = (q : ℤ)
  dim : m 202 = (d : ℤ)
  xs : RowAt m p x
  ys : RowAt m q y

theorem EdgeInput.keep (h : EdgeInput p q x y m) (lay : RowLayout W p q d)
    (fr : SameOutside edgeWrites m u) : EdgeInput p q x y u := by
  have hp := lay.pHigh
  have hq := lay.qHigh
  refine ⟨(fr 27 (by rw [mem_edgeWrites]; omega)).trans h.left,
    (fr 28 (by rw [mem_edgeWrites]; omega)).trans h.right,
    (fr 202 (by rw [mem_edgeWrites]; omega)).trans h.dim, ?_, ?_⟩
  · exact fun i => (fr _ (by rw [mem_edgeWrites]; omega)).trans (h.xs i)
  · exact fun i => (fr _ (by rw [mem_edgeWrites]; omega)).trans (h.ys i)

/-- Only these three working registers are live across a coordinate step. -/
structure Live (m : Memory) (k : ℕ) (a : ℤ) : Prop where
  one : m 20 = 1
  count : m 21 = (k : ℤ)
  acc : m 22 = a

theorem zero_exact (lay : RowLayout W p q d) (dim : m 202 = (d : ℤ)) :
    ∃ u, ExactRun W (block zeroOps) m u 3 edgeWrites ∧ Live u d 0 := by
  have room := lay.room
  have hd := lay.pEnd
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W zeroOps m := by
    simp [zeroOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dim, wd, one, zero]
    omega
  have writes : writesIn edgeWrites zeroOps m := by
    simp [zeroOps, writesIn, Named.Op.lower, Op.writeAddress, mem_edgeWrites]
  refine ⟨_, ExactRun.ofBlock zeroOps safe writes, ?_⟩
  constructor <;> simp [zeroOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dim]

/-- The two effective addresses are strictly inside the window, including
when the current coordinate is the last physical word of either row. -/
theorem RowLayout.addresses (lay : RowLayout W p q d) (i : Fin d) :
    (256 < p + i.val ∧ p + i.val < W.hi) ∧ (256 < q + i.val ∧ q + i.val < W.hi) :=
  ⟨⟨lay.pHigh.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left i.isLt p).trans_le lay.pEnd⟩,
   ⟨lay.qHigh.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left i.isLt q).trans_le lay.qEnd⟩⟩

/-- Two genuine indirect reads. Neither the address temporaries nor the
previous contents of the destination registers need any width bound. -/
theorem load_exact {a : ℤ} (i : Fin d) (lay : RowLayout W p q d)
    (input : EdgeInput p q x y m) (live : Live m (i.val + 1) a)
    (wx : bits (x i) ≤ (W.env 0).width) (wy : bits (y i) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block loadOps) m u 5 edgeWrites ∧
      Live u i.val a ∧ u 23 = x i ∧ u 24 = y i := by
  obtain ⟨⟨lp, hp⟩, ⟨lq, hq⟩⟩ := lay.addresses i
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ap : bits ((p : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hp.le
  have aq : bits ((q : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hq.le
  have ep : ((p : ℤ) + i.val).toNat = p + i.val := by omega
  have eq : ((q : ℤ) + i.val).toNat = q + i.val := by omega
  have p21 : p + i.val ≠ 21 := by omega
  have p23 : p + i.val ≠ 23 := by omega
  have p24 : p + i.val ≠ 24 := by omega
  have q21 : q + i.val ≠ 21 := by omega
  have q23 : q + i.val ≠ 23 := by omega
  have q24 : q + i.val ≠ 24 := by omega
  have safe : safeBlock W loadOps m := by
    simp [loadOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.one, live.count, input.left, input.right,
      ep, eq, p21, p23, p24, q21, q23, q24, input.xs i, input.ys i, wx, wy, wp, wq, wi,
      wc, one, ap, aq]
    omega
  have writes : writesIn edgeWrites loadOps m := by
    simp [loadOps, writesIn, Named.Op.lower, Op.writeAddress, mem_edgeWrites]
  refine ⟨_, ExactRun.ofBlock loadOps safe writes, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [loadOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, live.one,
      live.count, live.acc, input.left, input.right, ep, eq, p21, p23, p24, q21, q23, q24,
      input.xs i, input.ys i]

/-- The arithmetic path works on arbitrary signed words, including negative
accumulators. Only the actually consumed words enter the price certificate. -/
theorem add_exact {k : ℕ} {a b c : ℤ} (room : 256 < W.hi)
    (live : Live m k c) (xval : m 23 = a) (yval : m 24 = b)
    (hx : bits a ≤ w) (hy : bits b ≤ w) (hc : bits c ≤ (W.env 0).width)
    (width : 2*w + 2 ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block addOps) m u 4 edgeWrites ∧ Live u k (term a b + c) := by
  obtain ⟨dbl, add, prod⟩ := term_bits hx hy
  unfold term at prod
  have safe : safeBlock W addOps m := by
    simp [addOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.acc, xval, yval, hc]
    omega
  have writes : writesIn edgeWrites addOps m := by
    simp [addOps, writesIn, Named.Op.lower, Op.writeAddress, mem_edgeWrites]
  refine ⟨_, ExactRun.ofBlock addOps safe writes, ?_⟩
  constructor <;> simp [addOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    live.one, live.count, live.acc, xval, yval, term]

end CVPRelease.Edge
