import ExactCVP.ReleaseListHeaders
import ExactCVP.ReleaseHotFrames
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope

/-!
# Pre-execution bounds for the LIST headers and hot call frames

Both polynomials take a single natural number. In particular a pointer contributes
its binary width, even when the pointer itself is exponentially large.
-/

namespace CVPRelease.HeaderFee

open LinftySVP.Algorithm (Memory bits addressBits)
open ListHeaders (Args View Variant)

/-- At most 24 instructions, 17 source widths, and five extra bits for
the addition of the image length to the entry PC. -/
def Head (W : ℕ) : ℕ := (1 + 3 * (W + 5) + Nat.pow (18 * W + 8) 2) * 24

/-- The four stack blocks have 185 instructions in all. The guest charges
are separate, so neither of them is multiplied by this polynomial. -/
def Over (W : ℕ) : ℕ := (1 + 3 * W + Nat.pow (2 * W + 3) 2) * 185

/-- The scale is the denominator of the selected query. The ratio and
signed margin are measured as stored, without sign or positivity conditions. -/
structure ScalarWidths (W : ℕ) (a : Args) (D : ℕ) : Prop where
  count : a.K.size ≤ W
  split : a.split.size ≤ W
  exponent : a.a.size ≤ W
  x : a.x.size ≤ W
  y : a.y.size ≤ W
  b : bits a.b ≤ W
  q : bits a.q ≤ W
  scale : D.size ≤ W

/-- The row and column dimensions are bounded numerically. All other
bounds are binary. The matrix field of the view is absent from the price. -/
structure Sizes (W m n : ℕ) (a : Args) (d : View) (pc : ℕ) : Prop
    extends ScalarWidths W a d.D where
  rows : m ≤ W
  cols : n ≤ W
  free : a.F.size ≤ W
  wire : a.p.size ≤ W
  moves : a.moves.size ≤ W
  cache : a.cache.size ≤ W
  base : a.base.size ≤ W
  target : d.target.size ≤ W
  columns : d.columns.size ≤ W
  entry : pc.size ≤ W

variable {W m n pc : ℕ} {a : Args} {d : View}

/-- The dimensions contribute just their own binary lengths to the sum. -/
theorem Sizes.width_le (h : Sizes W m n a d pc) :
    ListHeaders.width m n a d ≤ 17 * W := by
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold ListHeaders.width ListHeaders.copyWidth
  cases h with
  | mk fields => cases fields; omega

/-- This accounts for a carry at the end of a relocated fragment, including
the case where both the entry PC and the free pointer are zero. -/
theorem address_le (v : Variant) {F : ℕ} (hf : F.size ≤ W) (hp : pc.size ≤ W) :
    addressBits (max F (pc + ListHeaders.ticks v)) ≤ W + 5 := by
  apply Nat.size_le.mpr
  have f := Nat.size_le.mp hf
  have p := Nat.size_le.mp hp
  have k := ListHeaders.ticks_bound v
  rw [pow_add, show (2 : ℕ)^5 = 32 by rfl]
  omega

/-- A single bound chosen before the caller selects an image or runs it. -/
theorem price_le (v : Variant) (h : Sizes W m n a d pc) :
    ListHeaders.price v m n a d pc ≤ Head W := by
  have addr := address_le v h.free h.entry
  have width := h.width_le
  unfold ListHeaders.price Head
  refine Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 addr) 1) (Nat.pow_le_pow_left ?_ 2)) (ListHeaders.ticks_bound v)
  omega

/-- Address comparisons may be non-strict, as for an empty array. -/
structure Below (a : Args) (d : View) : Prop where
  wire : a.p ≤ a.F
  moves : a.moves ≤ a.F
  cache : a.cache ≤ a.F
  base : a.base ≤ a.F
  target : d.target ≤ a.F
  columns : d.columns ≤ a.F

theorem Below.sizes (h : Below a d) (hm : m ≤ W) (hn : n ≤ W)
    (hf : a.F.size ≤ W) (hp : pc.size ≤ W) (hs : ScalarWidths W a d.D) :
    Sizes W m n a d pc := by
  have bound {i : ℕ} (hi : i ≤ a.F) := (Nat.size_le_size hi).trans hf
  exact ⟨hs, hm, hn, hf, bound h.wire, bound h.moves, bound h.cache, bound h.base,
    bound h.target, bound h.columns, hp⟩

/-- One binary frontier bound suffices for all the data addresses. -/
theorem price_le_of_frontier (v : Variant) (h : Below a d) (hm : m ≤ W) (hn : n ≤ W)
    (hf : a.F.size ≤ W) (hp : pc.size ≤ W) (hs : ScalarWidths W a d.D) :
    ListHeaders.price v m n a d pc ≤ Head W :=
  price_le v (h.sizes hm hn hf hp hs)

variable {H : ℕ} {s : Memory}

/-- The saved bank excludes 158, whose old contents are overwritten before
the push. Only the separate parent link and the remaining bank enter the sup. -/
theorem savedWidth_le (h : HotFrames.Words W s) : HotFrames.savedWidth s ≤ W := by
  refine max_le h.link (Finset.sup_le ?_)
  intro i hi
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
  exact h.bank i (List.mem_toFinset.mp mem) ne

theorem wordBound_le (h : HotFrames.Words W s) (hh : H.size ≤ W) :
    HotFrames.wordBound H s ≤ W :=
  max_le (savedWidth_le h) hh

/-- The caller can also use this estimate with any chosen word bound
at most W, without computing a supremum over the saved bank. -/
theorem frame_cost_le {w : ℕ} (hw : w ≤ W) (hh : H.size ≤ W) :
    TurnStack.cost H w 185 ≤ Over W := by
  change addressBits H ≤ W at hh
  unfold TurnStack.cost Over
  refine Nat.mul_le_mul_right 185 (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hh) 1) (Nat.pow_le_pow_left ?_ 2))
  omega

/-- The two guest bills occur once each, for arbitrary natural endpoints. -/
theorem total_le (h : HotFrames.Words W s) (hh : H.size ≤ W) (B C : ℕ) :
    HotFrames.total H (HotFrames.wordBound H s) B C ≤ B + C + Over W := by
  rw [HotFrames.total_eq]
  exact Nat.add_le_add_left (frame_cost_le (wordBound_le h hh) hh) _

#print axioms Head
#print axioms Over
#print axioms Sizes.width_le
#print axioms address_le
#print axioms price_le
#print axioms Below.sizes
#print axioms price_le_of_frontier
#print axioms savedWidth_le
#print axioms wordBound_le
#print axioms frame_cost_le
#print axioms total_le

end CVPRelease.HeaderFee
