import ExactCVP.ReleaseInputBoundsPowers

/-!
# All grid positions, ordered pairs and tolerances

These statements precede any geometric test. They apply even to positions
that fail the cut filter and to pairs whose second width is smaller.
-/

namespace CVPRelease.InputBounds

open Spec (Basis svpBits)
open Spine (Fits)
open CVP.Parameters (Schedule labels hot cold)
open CVPBase.Distance (mul_size)

variable {m n L b : ℕ} {A : Basis m n} {q : ℚ}

/-- Normalize a signed numerator and a positive denominator. Both bounds
refer to the presented pair, so no coprimality hypothesis is required. -/
theorem fits_ratio {a : ℤ} {d : ℕ} (hd : 0 < d)
    (ha : a.natAbs.size ≤ b) (hw : d.size ≤ b) : Fits b ((a : ℚ) / (d : ℚ)) := by
  let e : Forced.Entry := ⟨a, d⟩
  have he : 0 < e.den := hd
  have h := Rect.toRat_width e he
  rw [Forced.Entry.toRat_eq e he] at h
  exact fits_of_size ⟨h.1.trans ha, h.2.trans hw⟩

theorem fits_nat_mul (hq : Fits b q) (a : ℕ) : Fits (a.size + b) ((a : ℚ) * q) := by
  have hn := mul_size (a : ℤ) q.num
  rw [Int.natAbs_natCast] at hn
  have h := fits_ratio q.den_pos (hn.trans (Nat.add_le_add_left hq.size.1 a.size))
    (hq.size.2.trans (Nat.le_add_left b a.size))
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc, Rat.num_div_den] at h
  exact h

/-- Both components are positive already before squaring or cancellation. -/
theorem square_positive {g : Grid.Width} (hg : g ∈ Grid.squares (Grid.matrixGrid A)) :
    0 < g.1 ∧ 0 < g.2 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  obtain ⟨a, d, _⟩ := Grid.matrixGrid_valid A hp
  exact ⟨Nat.mul_pos a a, Nat.mul_pos d d⟩

theorem square_fields (hm : m ≤ L) (hn : n ≤ L) (hl : (svpBits A).length ≤ basisWire L)
    {g : Grid.Width} (hg : g ∈ Grid.squares (Grid.matrixGrid A)) :
    g.1.size ≤ 142 * base L ^ 9 ∧ g.2.size ≤ 142 * base L ^ 9 := by
  have hs := stored_poly hm hn (NetBounds.entryBits_le hl)
  have hb : 2 * Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits A)) ≤
      142 * base L ^ 9 := by omega
  have hw := Grid.square_bits (n := n) (u := Grid.denomBits m n (Grid.entryBits A))
    (v := m + Grid.entryBits A) hg
  exact ⟨hw.1.trans hb, hw.2.trans hb⟩

/-- The raw positive denominator and the normalized positive denominator
are both available, together with the exact decoding equation. -/
structure Scale (A : Basis m n) (q : ℚ) (L : ℕ) : Prop where
  raw : ∃ g ∈ Grid.squares (Grid.matrixGrid A), q = (g.1 : ℚ) / g.2 ∧
    0 < g.1 ∧ 0 < g.2 ∧ g.1.size ≤ W L ∧ g.2.size ≤ W L
  denominator : 0 < q.den
  positive : 0 < q
  fits : Fits (W L) q
  small : Fits (142 * base L ^ 9) q
  tolerance : ∀ c : Schedule, 0 ≤ ActualTags.tolerance c n q ∧
    Fits (W L) (ActualTags.tolerance c n q)

theorem labels_le (c : Schedule) (n : ℕ) : labels c n ≤ n :=
  (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)

theorem scale_bounds (hm : m ≤ L) (hn : n ≤ L) (hl : (svpBits A).length ≤ basisWire L)
    (hq : q ∈ GridSolve.widths A) : Scale A q L := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
  obtain ⟨a, d⟩ := square_positive hg
  obtain ⟨ha, hd⟩ := square_fields hm hn hl hg
  have upper : 142 * base L ^ 9 ≤ W L := power_le_W L (by decide) (by decide)
  have positive : 0 < GridSolve.decode g := by
    rw [GridSolve.decode_eq]
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast d)
  have small : Fits (142 * base L ^ 9) (GridSolve.decode g) := by
    rw [GridSolve.decode_eq, ← Int.cast_natCast]
    exact fits_ratio d (by rw [Int.natAbs_natCast]; exact ha) hd
  refine ⟨⟨g, hg, GridSolve.decode_eq g, a, d, ha.trans upper, hd.trans upper⟩,
    Rat.den_pos _, positive, small.mono upper, small, ?_⟩
  intro c
  rw [ActualTags.tolerance_eq]
  have ls : (labels c n).size ≤ base L ^ 9 :=
    Nat.size_le.mpr (((labels_le c n).trans (to_base hn)).trans_lt
      ((le_power L (by decide : 1 ≤ 9)).trans_lt Nat.lt_two_pow_self))
  exact ⟨mul_nonneg (Nat.cast_nonneg _) positive.le, (fits_nat_mul small _).mono
    ((show (labels c n).size + 142 * base L ^ 9 ≤ 143 * base L ^ 9 by omega).trans
      (power_le_W L (by decide) (by decide)))⟩

theorem grid_length (hm : m ≤ L) (hn : n ≤ L) (hl : (svpBits A).length ≤ basisWire L) :
    (GridSolve.widths A).length ≤ 21 * base L ^ 8 := by
  have hs := steps_poly hm hn (NetBounds.entryBits_le hl)
  have h1 := one_le_power L 8
  rw [GridSolve.widths, List.length_map, Grid.squares_length, Grid.matrixGrid, Grid.grid_length]
  unfold Grid.steps at hs
  omega

theorem positions_le (A : Basis m n) (d : ℕ) :
    (GridSolve.positions A d).length ≤ (GridSolve.widths A).length :=
  List.length_filter_le _ _

/-- Bounds for the direct scan and the nested scan in `GridSolve.walk`.
The product counts occurrences, including any repeated values. -/
structure GridBounds (A : Basis m n) (L : ℕ) : Prop where
  entries : Grid.entryBits A ≤ basisWire L
  length : (GridSolve.widths A).length ≤ W L
  short : (GridSolve.widths A).length ≤ 21 * base L ^ 8
  scale : ∀ q ∈ GridSolve.widths A, Scale A q L
  filtered : ∀ d, (GridSolve.positions A d).length ≤ W L
  pairs : ∀ d e, (GridSolve.positions A d).length * (GridSolve.positions A e).length ≤ W L
  walk : ∀ c : Schedule, let xs := GridSolve.positions A (cold c n)
                         let ys := GridSolve.positions A (hot c n)
                         xs.length + (xs.product ys).length ≤ W L

theorem grid_bounds (hm : m ≤ L) (hn : n ≤ L) (hl : (svpBits A).length ≤ basisWire L) :
    GridBounds A L := by
  have len := grid_length hm hn hl
  have short (d : ℕ) := (positions_le A d).trans len
  have prod (d e : ℕ) :
      (GridSolve.positions A d).length * (GridSolve.positions A e).length ≤
        441 * base L ^ 16 := by
    refine (Nat.mul_le_mul (short d) (short e)).trans_eq ?_
    rw [mul_mul_mul_comm, ← pow_add]
    rfl
  have upper : 21 * base L ^ 8 ≤ W L := power_le_W L (by decide) (by decide)
  refine ⟨NetBounds.entryBits_le hl, len.trans upper, len, fun _ => scale_bounds hm hn hl,
    fun d => (short d).trans upper,
    fun d e => (prod d e).trans (power_le_W L (by decide) (by decide)), ?_⟩
  intro c xs ys
  have h1 : xs.length ≤ 21 * base L ^ 16 :=
    (short _).trans (Nat.mul_le_mul_left _ (base_pow L (by decide)))
  have h2 : xs.length * ys.length ≤ 441 * base L ^ 16 := prod _ _
  rw [show (xs.product ys).length = xs.length * ys.length from List.length_product xs ys]
  exact (show xs.length + xs.length * ys.length ≤ 462 * base L ^ 16 by omega).trans
    (power_le_W L (by decide) (by decide))

theorem GridBounds.position (h : GridBounds A L) {d : ℕ} (hq : q ∈ GridSolve.positions A d) :
    Scale A q L ∧ n - (Projector.step A q n).cut.val + 16*d ≤ n :=
  ⟨h.scale q (List.mem_filter.mp hq).1, GridSolve.saved A hq⟩

#print axioms GridSolve.widths
#print axioms GridSolve.positions
#print axioms ActualTags.tolerance
#print axioms fits_ratio
#print axioms fits_nat_mul
#print axioms square_positive
#print axioms square_fields
#print axioms labels_le
#print axioms scale_bounds
#print axioms grid_length
#print axioms positions_le
#print axioms grid_bounds
#print axioms GridBounds.position

end CVPRelease.InputBounds
