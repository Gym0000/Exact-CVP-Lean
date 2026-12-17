import ExactCVP.ReleaseLabelMaterialProductLayout

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}
  {C : Twice.Cleared m n}

def productBody : Text :=
  .seq (callText ⟨225, by decide⟩ ⟨229, by decide⟩)
    (.seq shiftText (callText ⟨226, by decide⟩ ⟨230, by decide⟩))

def productText := scan productBody
def productProgram (pc : ℕ) : Program := fragment ctl (lowered productText) pc
def productTicks (r m n : ℕ) := scanTicks r (callTicks m n+(shiftTicks m+callTicks m n))

theorem product_size : (lowered productText).size = 97 := rfl
theorem product_clean : coinFree (lowered productText) = true := rfl
theorem product_rate (r m n : ℕ) : productTicks r m n = 5+r*(m*(20*n+42)+36) := by
  unfold productTicks scanTicks shiftTicks callTicks
  rw [(MatVec.rate m n).1]
  ring

def mids (C : Twice.Cleared m n) (A : IntTable u n) (h : Fin n → ℤ) (ids : Pairs r u) :
    IntTable r m := fun i => C.W' h (A (ids i).1) (A (ids i).2)

def deltas (C : Twice.Cleared m n) (A : IntTable u n) (ids : Pairs r u) :
    IntTable r m := fun i => C.Z' (A (ids i).1) (A (ids i).2)

structure Bounds (w : ℕ) (C : Twice.Cleared m n) (A : IntTable u n) (h : Fin n → ℤ) : Prop where
  rows : FitsTable w A
  shift : Fits w h
  matrix : FitsTable w C.matrix
  first : Fits w C.first

structure Result (b : Bases) (C : Twice.Cleared m n) (A : IntTable u n) (h : Fin n → ℤ)
    (ids : Pairs r u) (s : Memory) : Prop where
  material : Material b A h ids s
  original : Original b C s
  mid : TableAt s b.mid (mids C A h ids)
  delta : TableAt s b.delta (deltas C A ids)

structure ProductAt (b : Bases) (C : Twice.Cleared m n) (A : IntTable u n) (h : Fin n → ℤ)
    (ids : Pairs r u) (i : Fin r) (s : Memory) : Prop where
  mid : RowAt s (b.mid+i.val*m) (mids C A h ids i)
  delta : RowAt s (b.delta+i.val*m) (deltas C A ids i)

theorem ProductAt.keep {i : Fin r} (d : ProductAt b C A h ids i s)
    (eq : On (part b m i) s z) : ProductAt b C A h ids i z :=
  ⟨fun j => (eq _ (Finset.mem_union_left _ (slot_mem _ j))).trans (d.mid j),
   fun j => (eq _ (Finset.mem_union_right _ (slot_mem _ j))).trans (d.delta j)⟩

theorem Bounds.extended (a : Bounds w C A h) (ids : Pairs r u) :
    FitsTable (w+2) C.matrix ∧ FitsTable (w+2) (sums A h ids) ∧
    FitsTable (w+2) (diffs A ids) ∧ ∀ j, bits (C.first j)+1 ≤ MatVec.sumWidth (w+2) n := by
  obtain ⟨plus, minus, _⟩ := rows_fit a.rows a.shift ids
  exact ⟨fun i j => (a.matrix i j).trans (by omega), plus,
    fun i j => (minus i j).trans (by omega),
    fun j => by have := a.first j; unfold MatVec.sumWidth; omega⟩

theorem product_step (l : Layout W b u r m n) (d : Material b A h ids s) (c : Original b C s)
    (a : Bounds w C A h) (wide : 3*(w+2) ≤ W.width)
    (i : Fin r) (one : s 231 = 1) (index : s 233 = (i.val : ℤ)) :
    ∃ z, ExactRun W productBody s z (callTicks m n+(shiftTicks m+callTicks m n))
      (partWrites b m i) ∧ ProductAt b C A h ids i z := by
  obtain ⟨hc, hp, hq, ht⟩ := a.extended ids
  obtain ⟨t, first, out, raw⟩ := call_exact 225 229 (by decide) (by decide)
    i l.label.len l.matrix l.dest.left l.images.left
    (l.matrixProd.mono_right Finset.subset_union_left)
    (l.plusFree.mono_right Finset.subset_union_left) c.num d.input.args.cols c.base
    d.input.args.plus c.mid index c.data (d.plus i) hc (hp i) wide
  have first' := first.enlarge (show _ ⊆ partWrites b m i from
    Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left)
  have ct := c.keep l (first'.frame.mono (part_sub ..))
  have shiftLayout : Duo W (b.mid+i.val*m) b.target m :=
    ⟨l.images.left.row i, l.target, l.targetProd.symm.mono_left
      ((row_sub _ _ i).trans Finset.subset_union_left)⟩
  have width : MatVec.sumWidth (w+2) n+1 ≤ (W.env 0).width := by
    have hn : n.size ≤ addressBits W.hi := Nat.size_le_size l.shift.len
    simp only [MatVec.sumWidth, Window.env, Nat.max_zero]
    omega
  obtain ⟨v, shift, mid⟩ := shift_exact shiftLayout
    ((first'.frame 231 (l.part_reg i _ (by decide) (by decide))).trans one)
    ct.num out ct.target raw ct.first (image_fits hc (hp i)) ht width
  have shift' := shift.enlarge (show _ ⊆ partWrites b m i from
    Finset.union_subset_union Finset.subset_union_right Finset.subset_union_left)
  have pre := first'.seq shift'
  have before := pre.frame.mono (part_sub ..)
  have cv := c.keep l before
  have dv := d.keep l before
  obtain ⟨z, last, _, delta⟩ := call_exact 226 230 (by decide) (by decide)
    i l.label.len l.matrix l.dest.right l.images.right
    (l.matrixProd.mono_right Finset.subset_union_right)
    (l.minusFree.mono_right Finset.subset_union_right) cv.num dv.input.args.cols cv.base
    dv.input.args.minus cv.delta ((pre.frame 233 (l.part_reg i _ (by decide) (by decide))).trans index)
    cv.data (dv.minus i) hc (hq i) wide
  have sep : Disjoint (rg (b.mid+i.val*m) m) (callWrites (b.delta+i.val*m) m) := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr ?_, (l.images.row i).sep⟩
    intro j hj e
    have := (l.images.left.row i).above hj
    rw [mem_callTemps] at e
    omega
  exact ⟨z, first'.seq (shift'.seq (last.enlarge
    (Finset.union_subset_union Finset.subset_union_left Finset.subset_union_right))),
    keepRow mid sep last.frame, delta⟩

theorem product_exact (l : Layout W b u r m n) (d : Material b A h ids s) (c : Original b C s)
    (a : Bounds w C A h) (wide : 3*(w+2) ≤ W.width) :
    ∃ z, ExactRun W productText s z (productTicks r m n) (productWrites b r m) ∧
      Result b C A h ids z := by
  obtain ⟨z, path, done⟩ := scan_exact l.label.room l.label.len d.input.args.count
    (part b m) (ProductAt b C A h ids) (fun _ e => l.images.above e) product_low (by decide)
    (fun i => both_sub _ _ _ i) (fun _ _ ne => l.images.slices ne)
    (fun _ _ _ v eq => v.keep eq)
    (fun i _ fr => product_step l (d.keep l fr) (c.keep l fr) a wide i)
  exact ⟨z, path, d.keep l path.frame, c.keep l path.frame,
    fun i => (done i).mid, fun i => (done i).delta⟩

theorem product_run (l : Layout W b u r m n) (d : Material b A h ids s) (c : Original b C s)
    (a : Bounds w C A h) (wide : 3*(w+2) ≤ W.width) :
    Runs W productText s (productTicks r m n) (productWrites b r m) (Result b C A h ids) ∧
    PrefixIn productText s (productTicks r m n) (productWrites b r m) := by
  obtain ⟨_, path, done⟩ := product_exact l d c a wide
  exact ⟨path.runs done, path.writes⟩

#print axioms productText
#print axioms productProgram
#print axioms productTicks
#print axioms product_run

end CVPRelease.LabelMaterial
