import ExactCVP.ReleaseScoreRAMScalar

/-!
# Coefficient table and destination

The descriptor stays read-only. The output need only be disjoint from
the three input regions. No destination or working value is prescribed.
-/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

variable {W : Window} {s y : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable u n}

structure TableLayout (W : Window) (p q r out m n u : ℕ) : Prop where
  xHigh : 258 ≤ p
  vHigh : 258 ≤ q
  zHigh : 258 ≤ r
  outHigh : 258 ≤ out
  xEnd : p + m*n ≤ W.hi
  vEnd : q + m ≤ W.hi
  zEnd : r + u*n ≤ W.hi
  outEnd : out + u ≤ W.hi
  xFree : Disjoint (rg p (m*n)) (rg out u)
  vFree : Disjoint (rg q m) (rg out u)
  zFree : Disjoint (rg r (u*n)) (rg out u)

theorem TableLayout.room (h : TableLayout W p q r out m n u) : 256 < W.hi := by
  have := h.outHigh
  have := h.outEnd
  omega

theorem TableLayout.select (h : TableLayout W p q r out m n u) (i : Fin u) :
    Layout W p q (r+i.val*n) m n := by
  refine ⟨h.xHigh, h.vHigh, h.zHigh.trans (Nat.le_add_right ..), h.xEnd, h.vEnd, ?_⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) r).trans h.zEnd

theorem TableLayout.slot (h : TableLayout W p q r out m n u) (i : Fin u) :
    258 ≤ out+i.val ∧ out+i.val < W.hi :=
  ⟨h.outHigh.trans (Nat.le_add_right ..), (Nat.add_lt_add_left i.isLt out).trans_le h.outEnd⟩

structure TableArgs (p q r out m n u : ℕ) (s : Memory) : Prop extends Args p q r m n s where
  count : s 215 = (u : ℤ)
  dest : s 216 = (out : ℤ)

structure TableInput (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (s : Memory) : Prop where
  args : TableArgs p q r out m n u s
  xs : TableAt s p X
  vs : RowAt s q v
  zs : TableAt s r Z

theorem row_keep {b d : ℕ} {x : Fin d → ℤ} (h : RowAt s b x) (high : 258 ≤ b)
    (dis : Disjoint (rg b d) (rg out u)) (fr : SameOutside (tableWrites out u) s y) :
    RowAt y b x := by
  intro j
  have cell : b+j.val ∈ rg b d := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
  have free := Finset.disjoint_left.mp dis cell
  rw [mem_rg] at free
  exact (fr _ (by rw [mem_tableWrites]; omega)).trans (h j)

theorem TableInput.keep (h : TableInput p q r out X v Z s) (lay : TableLayout W p q r out m n u)
    (fr : SameOutside (tableWrites out u) s y) : TableInput p q r out X v Z y := by
  have := lay.outHigh
  have keep (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 216) : y a = s a :=
    fr a (by rw [mem_tableWrites]; omega)
  refine ⟨⟨⟨(keep 210 (by decide) (by decide)).trans h.args.rows,
    (keep 211 (by decide) (by decide)).trans h.args.cols,
    (keep 212 (by decide) (by decide)).trans h.args.matrix,
    (keep 213 (by decide) (by decide)).trans h.args.target,
    (keep 214 (by decide) (by decide)).trans h.args.coeff⟩,
    (keep 215 (by decide) (by decide)).trans h.args.count,
    (keep 216 (by decide) (by decide)).trans h.args.dest⟩, ?_,
    row_keep h.vs lay.vHigh lay.vFree fr, ?_⟩
  · exact Edge.tableAt_iff_flat.mpr
      (row_keep (Edge.tableAt_iff_flat.mp h.xs) lay.xHigh lay.xFree fr)
  · exact Edge.tableAt_iff_flat.mpr
      (row_keep (Edge.tableAt_iff_flat.mp h.zs) lay.zHigh lay.zFree fr)

/-- k is the number left, i the number already written. -/
structure Cursor (r out n k i : ℕ) (s : Memory) : Prop where
  one : s 25 = 1
  ptr : s 28 = ((r+i*n : ℕ) : ℤ)
  count : s 30 = (k : ℤ)
  dest : s 31 = ((out+i : ℕ) : ℤ)

theorem Cursor.keep {k i : ℕ} (h : Cursor r out n k i s) (fr : SameOutside coreWrites s y) :
    Cursor r out n k i y :=
  ⟨(fr 25 (by decide)).trans h.one, (fr 28 (by decide)).trans h.ptr,
    (fr 30 (by decide)).trans h.count, (fr 31 (by decide)).trans h.dest⟩

theorem TableInput.ready (h : TableInput p q r out X v Z s) (i : Fin u) {k : ℕ}
    (c : Cursor r out n k i.val s) : Ready p q (r+i.val*n) X v (Z i) s :=
  ⟨h.args.rows, h.args.cols, h.args.matrix, h.args.target, c.one, c.ptr, h.xs, h.vs, h.zs i⟩

noncomputable def scores (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n) : Fin u → ℤ :=
  fun i => score X v (Z i)

/-- One outer iteration can write just one high word. -/
def cellWrites (a : ℕ) : Finset ℕ := insert a lowWrites

theorem cell_sub (out : ℕ) (i : Fin u) : cellWrites (out+i.val) ⊆ tableWrites out u := by
  apply Finset.insert_subset
  · exact Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  · exact Finset.subset_union_left

structure Filling (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (k : ℕ) (s : Memory) : Prop where
  input : TableInput p q r out X v Z s
  cursor : Cursor r out n k (u-k) s
  written : ∀ i : Fin u, i.val < u-k → s (out+i.val) = scores X v Z i
  last : ∀ i : Fin u, i.val+1 = u-k → s 220 = scores X v Z i

theorem table_ctrl (out u : ℕ) : ctl ∈ tableWrites out u :=
  Finset.mem_union_left _ (show ctl ∈ lowWrites by decide)

theorem Filling.control {k : ℕ} (h : Filling p q r out X v Z k s)
    (lay : TableLayout W p q r out m n u) : Filling p q r out X v Z k (s.update ctl 1) := by
  have eq : ctl = 256 := rfl
  refine ⟨h.input.keep lay ((SameOutside.refl _ s).update (table_ctrl out u) 1), ?_, ?_, ?_⟩
  · constructor <;> simp [eq, Finsupp.update_apply, h.cursor.one, h.cursor.count, h.cursor.ptr,
      h.cursor.dest]
  · intro i hi
    have := (lay.slot i).1
    have ne : out+i.val ≠ ctl := by omega
    simp [Finsupp.update_apply, ne, h.written i hi]
  · intro i hi
    simp [Finsupp.update_apply, eq, h.last i hi]

theorem table_init (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s) :
    ∃ a, Traced W (block tableOps) s a 4 lowWrites [none,none,none,none] ∧
      a 220 = s 220 ∧ Filling p q r out X v Z u a := by
  have room := lay.room
  have := lay.zEnd
  have := lay.outEnd
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wo : addressBits out ≤ (W.env 0).width := address_word (i := out) (by omega)
  have wu : addressBits u ≤ (W.env 0).width := address_word (i := u) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W tableOps s := by
    simp [tableOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.args.coeff, h.args.count, h.args.dest,
      wr, wo, wu, one]
    omega
  have writes : writesIn lowWrites tableOps s := by
    simp [tableOps, writesIn, Named.Op.lower, Op.writeAddress, mem_lowWrites]
  have path := ExactRun.ofBlock tableOps safe writes
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [tableOps, Named.Op.lower]) rfl⟩,
    ?_, h.keep lay (path.frame.mono Finset.subset_union_left), ?_, ?_, ?_⟩
  · simp [tableOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
  · constructor <;> simp [tableOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.args.coeff, h.args.count, h.args.dest]
  · intro i hi
    omega
  · intro i hi
    omega

end CVPRelease.ScoreRAM
