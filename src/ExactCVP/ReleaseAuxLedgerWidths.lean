import ExactCVP.ReleaseAuxLedgerList

/-! # Original fields, unreduced margins and live counts -/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (State bits)
open ListSpine (Entry desc seed variance pick)
open RootReturn (Data)
open AuxEntry (Job Valid)
open SpineRise (Fits)
open WindowStep (inputBits)
open ScalarBounds (size_add size_mul)

variable {m n H g a b pc grow : ℕ} {D : Data m n} {s : State} {j : Job m n}

/-- All width assumptions for the surrounding list program. Only the
original cache, seed, descriptor, rank and binary address lengths occur. -/
structure Sizes (D : Data m n) (H pc grow b : ℕ) : Prop where
  rank : n ≤ b
  words : D.width ≤ b
  data : inputBits (LevelReuse.prepare D.A D.t) (seed D) ≤ b
  heap : (H+14).size ≤ b
  site : (pc+5459).size ≤ b
  increment : grow.size ≤ b

/-- Upper bound on the doubling count of a single parent record. -/
def levels (b : ℕ) := 24 * Nat.pow (b+2) 4

/-- Maximum length of one stored, possibly unreduced, numerator or denominator. -/
def fields (b : ℕ) := 3*b + b*(levels b + 4*(b+2) + 4)

/-- Maximum length of either word of the target from the preceding record. -/
def marginBits (b : ℕ) := 2*fields b + levels b + 1

theorem rank_length (hn : n ≤ b) : SpineRise.lengthBound n ≤ b+2 := by
  rw [SpineRise.lengthBound,ScalarBounds.bits_eq_size]
  exact Nat.add_le_add_right ((Setup.size_self n).trans hn) _

theorem depth_le (hn : n ≤ b) : SpineRise.depthBound n ≤ levels b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rank_length hn) 4)

theorem fieldBound_le {f : ℕ} (hn : n ≤ b) (hf : f ≤ b) :
    SpineRAM.fieldBound n f ≤ fields b := by
  have len := (Setup.size_self n).trans hn
  simp only [SpineRAM.fieldBound,fields,levels,Nat.pow_eq]
  gcongr

theorem Sizes.den (h : Sizes D H pc grow b) :
    bits (Twice.inputDen D.A D.t) ≤ b :=
  (le_max_left ..).trans ((le_max_right ..).trans h.data)

theorem Sizes.address (h : Sizes D H pc grow b) {off : ℕ} (ho : off ≤ 5459) :
    (pc+off).size ≤ b :=
  (Nat.size_le_size (Nat.add_le_add_left ho _)).trans h.site

/-- The rank of the chosen original problem enters the exit by its index.
The numerical index itself is polynomial in the original rank width. -/
theorem pick_le (e : Entry D H g a s) (hn : n ≤ b) :
    (pick D).index ≤ (b+2)^3 := by
  have bound := (ForestArgs.chosen_index D.A (variance D) e.positive).2
  rw [Regime.logarithm_eq] at bound
  exact (SpineRise.index_le (n := n) bound).trans (Nat.pow_le_pow_left (rank_length hn) _)

/-- Bound the supremum in the actual loop by estimates for the initial
cache. The selected projected fields are never assumed small. -/
theorem fieldBits_le (e : Entry D H g a s) (h : Sizes D H pc grow b) :
    (desc D H g a).fieldBits ≤ fields b := by
  have schedule := SpineRise.schedule (LevelReuse.prepare D.A D.t) e.positive
    (p := seed D) (s := variance D) rfl
    (Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg D.A) e.positiveWidth)
    (NextNorm.seed_lengths (GramRebase.original D.A D.t) e.full (seed D))
  apply le_trans _ (fieldBound_le h.rank h.data)
  apply Finset.sup_le
  intro i _
  have atRow := schedule.fields i.val i.isLt
  exact max_le atRow.num atRow.den

/-- The descent leaves six words per frame. This bound is independent
of the number of allocated forest records. -/
theorem first_bits (h : Sizes D H pc grow b) (g a : ℕ) :
    (desc D H g a).firstFree.size ≤ b+5 := by
  have len : (desc D H g a).frames.length.size ≤ b+1 :=
    (Setup.size_self _).trans ((desc D H g a).length.2.trans (Nat.succ_le_succ h.rank))
  have prod := size_mul (show (6:ℕ).size ≤ 3 by decide) len
  exact size_add (h.heap.trans (Nat.le_add_right b 4))
    (prod.trans (by omega : 3 + (b+1) ≤ b+4))

/-- The final frontier uses the product n * grow only through its size. -/
theorem ceiling_bits (h : Sizes D H pc grow b) (g a : ℕ) :
    (ListSpine.ceiling D H g a grow).size ≤ 2*b+6 := by
  have mul := size_mul ((Setup.size_self n).trans h.rank) h.increment
  have first := first_bits h g a
  exact size_add (first.trans (by omega : b+5 ≤ 2*b+5)) (mul.trans (by omega))

/-- The parent computes the margin from its own winning index. Its exact
instruction count and the widths of both unreduced words are controlled
without charging the value of the corresponding power of two. -/
theorem margin_count (ok : Valid j) (hn : n ≤ b) (prior : Fits (fields b) j.prior) :
    let i := j.parent.result.index
    SpineRise.parentTicks n i = 28 + 7*(2*n-1).size + 6*SpineRise.depth n i ∧
    SpineRise.parentTicks n i ≤ 28 + 7*(b+2) + 6*levels b ∧
    Fits (marginBits b) j.margin := by
  intro i
  have idx : i ≤ Pick.count n := by
    unfold i
    rw [ok.prev.computed]
    exact (Pick.choose_min _ _ ok.positive).2.1
  have size := (SpineRise.log_le n).trans (rank_length hn)
  have power := (SpineRise.depth_le idx).trans (depth_le hn)
  have fit := SpineRise.target_bits prior idx
  have big : 2*fields b + SpineRise.depthBound n + 1 ≤ marginBits b :=
    Nat.add_le_add_right (Nat.add_le_add_left (depth_le hn) _) _
  exact ⟨SpineRise.parent_count ..,by rw [SpineRise.parent_count]; omega,
    fit.num.trans big,fit.den.trans big⟩

/-- Width of the nine published operands, including both margin words
and the count in register 150. The count is the length before filtering. -/
theorem publish_width (ok : Valid j) (h : ArrayBounds j pc b)
    (prior : Fits (fields b) j.prior) :
    AuxPublish.width (AuxSeal.problem ok) (j.rows.length : ℤ) ≤ 7*b + 2*marginBits b := by
  obtain ⟨_,mat,vec,_,_⟩ := LayerCache.order j.free m n j.cur.start
  have hm := (Setup.size_self m).trans h.shape.ambient
  have hl := (Setup.size_self j.rank).trans h.shape.dim
  have hn := (Setup.size_self n).trans h.shape.original
  have target := (Nat.size_le_size (vec.trans j.score_end)).trans h.shape.frontier
  have matrix := (Nat.size_le_size mat).trans target
  have den := h.denominator
  have count := (count_bits h ok).2.1
  obtain ⟨num,div⟩ := (margin_count ok h.shape.original prior).2.2
  change m.size + j.rank.size + (LayerCache.matrix j.free m n).size +
    (LayerCache.target j.free m n j.cur.start).size + n.size + bits j.den +
    bits j.margin.num + bits j.margin.den + bits (j.rows.length : ℤ) ≤ _
  omega

/-- The two margin words come from the stored predecessor even when its
cut is zero and its starting column equals the current starting column. -/
theorem prior_fits (e : Entry D H g a s) (h : Sizes D H pc grow b)
    {i : ℕ} (hi : i+1 < (desc D H g a).frames.length) (xs : SpineLaw.Table) (u : State) :
    Fits (fields b) (AuxRequest.job (desc D H g a) (GramScale.columns D.A D.t)
      (GramScale.rhs D.A D.t) i hi xs u).prior := by
  let x := desc D H g a
  let r : Fin x.frames.length := ⟨i,Nat.lt_of_succ_lt hi⟩
  let val := fun k : Fin x.frames.length =>
    let p := SpineRAM.actual x.seed k.val x.frames[k.val]
    max (bits p.num) (bits p.den)
  have le : val r ≤ x.fieldBits := Finset.le_sup (f := val) (Finset.mem_univ _)
  have fit := le.trans (fieldBits_le e h)
  exact ⟨(le_max_left ..).trans fit,(le_max_right ..).trans fit⟩

#print axioms levels
#print axioms fields
#print axioms marginBits
#print axioms fieldBits_le
#print axioms first_bits
#print axioms ceiling_bits
#print axioms margin_count
#print axioms publish_width
#print axioms prior_fits

end CVPRelease.AuxLedger
