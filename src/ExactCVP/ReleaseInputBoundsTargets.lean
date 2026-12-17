import ExactCVP.ReleaseInputBoundsGrid

/-!
# Input fields for both branches of every warm trial

The accumulator proof runs over an arbitrary row and an arbitrary tag.
It also supplies the widths used by the physical warm-target routine.
The projection invariant is initialized here, before building any rows.
-/

namespace CVPRelease.InputBounds

open Spec (Basis cvpBits svpBits)
open Spine (Fits)
open LinftySVP.Algorithm (bits bits_mul_bound bits_add_bound)
open WarmTargets (Acc selected halfBits width)
open ActualTags (queries)

variable {m n b k L : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {s : CVPBase.LLLState m n}

/-- A pair of signed machine words with a positive second word. -/
theorem fits_pair {x y : ℤ} (hy : 0 < y) (hx : bits x ≤ b) (hw : bits y ≤ b) :
    Fits b ((x : ℚ) / (y : ℚ)) := by
  have pos : 0 < y.natAbs := Int.natAbs_pos.mpr hy.ne'
  have h := fits_ratio pos hx hw
  rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hy] at h
  exact h

theorem fits_sum {a c : ℕ} {q r : ℚ} (hq : WarmTargets.Fits a q)
    (hr : WarmTargets.Fits c r) : Fits (c + a + 1) (q + r) := by
  have l := (bits_mul_bound q.num (r.den : ℤ)).trans (Nat.add_le_add hq.1 hr.2)
  have h := (bits_mul_bound r.num (q.den : ℤ)).trans (Nat.add_le_add hr.1 hq.2)
  have d := (bits_mul_bound (r.den : ℤ) (q.den : ℤ)).trans (Nat.add_le_add hr.2 hq.2)
  rw [Nat.add_comm a] at l
  rw [← WarmTargets.combine]
  exact fits_pair (mul_pos (by exact_mod_cast r.den_pos) (by exact_mod_cast q.den_pos))
    (bits_add_bound _ _ l h) (Nat.le_succ_of_le d)

/-- Every partial sum, including the zero-column initialization. The
denominator remains positive even if the selected terms cancel exactly. -/
theorem selected_acc (a : Fin n → ℚ) (w : Fin n → Bool)
    (ha : ∀ j, WarmTargets.Fits b (a j)) (hk : k ≤ n) :
    ∃ x y, Acc b k (selected a w k) x y := by
  induction k with
  | zero =>
    rw [WarmTargets.selected_zero]
    exact ⟨_, _, WarmTargets.start b⟩
  | succ k ih =>
    obtain ⟨x, y, h⟩ := ih (Nat.le_of_lt hk)
    let i : Fin n := ⟨k, hk⟩
    rw [WarmTargets.selected_step a w i]
    exact ⟨_, _, WarmTargets.accumulate h (ha i) (WarmTargets.digit_bits w i)⟩

theorem warm_rows (fields : WarmTargets.Widths b A t) (w : Fin n → Bool) (i : Fin m) :
    Fits (width n b) ((queries A t w).1 i) ∧ Fits (halfBits n b) ((queries A t w).2 i) := by
  obtain ⟨x, y, acc⟩ := selected_acc (A i) w (fields.matrix i) le_rfl
  obtain ⟨value, hx, hd⟩ := WarmTargets.halve acc
  have right := fits_pair (add_pos acc.pos acc.pos) hx hd
  rw [value] at right
  obtain ⟨leftEq, rightEq⟩ := WarmTargets.queries_row A t w i
  rw [leftEq, rightEq]
  exact ⟨fits_sum (fields.target i) (c := halfBits n b) right.size, right⟩

theorem warm_width (hn : n ≤ L) : width n (base L ^ 3) ≤ 4 * base L ^ 4 := by
  have h1 := one_le_power L 3
  have h2 := one_le_power L 4
  have hb := le_base L
  rw [WarmTargets.width_eq]
  calc
    _ ≤ base L * (3 * base L ^ 3) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
    _ = 3 * base L ^ 4 + 1 := by ring
    _ ≤ _ := by omega

/-- A full CVP wire for each resulting target, with the *changed* basis. -/
theorem target_wire (hm : m ≤ L) (hl : (svpBits A).length ≤ basisWire L)
    (ht : ∀ i, Fits (4 * base L ^ 4) (t i)) :
    (cvpBits A t).length ≤ 21 * base L ^ 5 := by
  have h1 := one_le_power L 4
  have hrow (i : Fin m) : Wire.fractionLength (t i) ≤ 20 * base L ^ 4 := by
    obtain ⟨a, d⟩ := (ht i).size
    rw [Wire.fractionLength_eq]
    omega
  rw [Wire.cvpBits_length, ← Wire.svpBits_length]
  calc
    _ ≤ basisWire L + ∑ _i : Fin m, 20 * base L ^ 4 :=
      Nat.add_le_add hl (Finset.sum_le_sum fun i _ => hrow i)
    _ = base L ^ 5 + m * (20 * base L ^ 4) := by
      rw [basisWire_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ base L ^ 5 + base L * (20 * base L ^ 4) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (to_base hm)) _
    _ = _ := by ring

theorem projection_width (hm : m ≤ L) (hn : n ≤ L) :
    ProjectionBits.poly m n (4 * base L ^ 4) ≤ W L := by
  have hm' := (to_base hm).trans (le_power L (d := 4) (by decide))
  have hn' := (to_base hn).trans (le_power L (d := 4) (by decide))
  have h1 := one_le_power L 4
  calc
    _ ≤ (m + n + 4 * base L ^ 4 + 2)^4 := ProjectionBits.poly_le_fourth ..
    _ ≤ (8 * base L ^ 4)^4 := Nat.pow_le_pow_left (by omega) _
    _ = 8^4 * base L ^ 16 := by rw [mul_pow, ← pow_mul]
    _ ≤ W L := power_le_W L (by decide) (by decide)

/-- One target as consumed by a table call. The projection bound is
preserved by `ProjectionBits.Bounds.suffix` without growing the width. -/
structure Target (A : Basis m n) (t : Fin m → ℚ) (L : ℕ) : Prop where
  fields : ∀ i, Fits (W L) (t i)
  small : ∀ i, Fits (4 * base L ^ 4) (t i)
  length : (cvpBits A t).length ≤ W L
  short : (cvpBits A t).length ≤ 21 * base L ^ 5
  projection : ProjectionBits.Bounds (W L) A t

theorem target_bounds (hm : m ≤ L) (hn : n ≤ L) (full : LinearIndependent ℚ A.col)
    (hl : (svpBits A).length ≤ basisWire L) (ha : ∀ i j, Fits (4 * base L ^ 4) (A i j))
    (ht : ∀ i, Fits (4 * base L ^ 4) (t i)) : Target A t L := by
  have p := ProjectionBits.bounds full ha ht
  have hw := projection_width hm hn
  have len := target_wire hm hl ht
  exact ⟨fun i => (ht i).mono (power_le_W L (by decide) (by decide)), ht,
    len.trans (power_le_W L (by decide) (by decide)), len,
    ⟨fun k hk i => (p.target k hk i).mono hw,
      fun k hk j i => (p.column k hk j i).mono hw, fun k hk => (p.normSq k hk).mono hw,
      fun j i => (p.gs j i).mono hw, fun j => (p.lengthSq j).mono hw⟩⟩

/-- All target inputs, including the direct call, before any tag test. -/
structure Targets (A : Basis m n) (t : Fin m → ℚ) (L : ℕ) : Prop where
  sources : WarmTargets.Widths (base L ^ 3) A t
  machineWidth : width n (base L ^ 3) ≤ W L
  direct : Target A t L
  warm : ∀ w, Target A (queries A t w).1 L ∧ Target A (queries A t w).2 L

theorem Input.targets (h : Input B t L) (st : StateBounds B s L k) : Targets s.basis t L := by
  have small := Nat.pow_le_pow_left h.scale 3
  have field (i j) : Fits (base L ^ 3) (s.basis i j) := (st.stage.basis i j).mono small
  have ht (i) : Fits (base L ^ 3) (t i) :=
    (h.target i).mono ((to_base le_rfl).trans (le_power L (by decide)))
  have src : WarmTargets.Widths (base L ^ 3) s.basis t :=
    ⟨fun i j => (field i j).size, fun i => (ht i).size⟩
  have hwidth := warm_width h.cols
  have grow : base L ^ 3 ≤ 4 * base L ^ 4 :=
    (base_pow L (by decide : 3 ≤ 4)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have build (y : Fin m → ℚ) (hy : ∀ i, Fits (4 * base L ^ 4) (y i)) : Target s.basis y L :=
    target_bounds h.rows h.cols st.stage.represents.independent st.wire
      (fun i j => (field i j).mono grow) hy
  refine ⟨src, hwidth.trans (power_le_W L (by decide) (by decide)),
    build t (fun i => (ht i).mono grow), ?_⟩
  intro w
  have half : halfBits n (base L ^ 3) ≤ 4 * base L ^ 4 :=
    le_trans (by unfold width; omega) hwidth
  exact ⟨build _ fun i => (warm_rows src w i).1.mono hwidth,
    build _ fun i => (warm_rows src w i).2.mono half⟩

#print axioms ActualTags.queries
#print axioms WarmTargets.width
#print axioms fits_pair
#print axioms fits_sum
#print axioms selected_acc
#print axioms warm_rows
#print axioms warm_width
#print axioms target_wire
#print axioms projection_width
#print axioms target_bounds
#print axioms Input.targets

end CVPRelease.InputBounds
