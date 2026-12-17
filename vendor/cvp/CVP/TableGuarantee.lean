module

public import CVP.NearTable
import Mathlib.Tactic.Linarith

/-!
# Positive-parameter table sandwich

Conditional only on convex coverage and the geometric hits of the roots,
plus the input, scale and cap conditions. The program does not know the
optimum, the desired inner points, or their witnessing displacements.
This proves the deterministic part of (1), not its sampling or size bound.
-/

public section
namespace CVP.NearTable

open CVPBase.Distance CVP.Candidates CVP.FixedMoves CVP.MoveGeometry

variable {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ}
    {us roots : List (Fin n → ℤ)} {a b : Fin n → ℤ} {δ : ℚ} {R : ℝ}

theorem residual_sub (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (a u : Fin n → ℤ) :
    residual B t (a - u) = residual B t a - point B u := by
  rw [FixedMoves.residual, FixedMoves.residual, point_sub, sub_right_comm]

theorem Near.geometric (h : Near B t δ a) :
    ∀ v ∈ lattice B, ‖residual B t a‖^2 ≤ ‖residual B t a - v‖^2 + (δ : ℝ) := by
  rintro _ ⟨u, rfl⟩
  rw [← residual_sub, norm_residual_sq, norm_residual_sq]
  exact_mod_cast h (a-u)

theorem closest_inner (h : Closest B t a) :
    Cell (lattice B) (3/2) (residual B t a) := by
  have hz : Near B t 0 a := fun z => by rw [add_zero]; exact h z
  intro v hv
  have hd := hz.geometric v hv
  rw [norm_sub_sq_real, Rat.cast_zero] at hd
  linarith only [hd, sq_nonneg ‖v‖]

/-- Modulo two in the original coefficient lattice, including negative
coefficients. Every real lattice displacement here has an integer lift. -/
theorem same_parity (h : parity b = parity a) : ∃ u, b = move a u := by
  refine ⟨fun j => (a j - b j) / 2, ?_⟩
  funext j
  have hj : b j % 2 = a j % 2 := congrFun h j
  simp only [move]
  omega

theorem inner_unique (hB : LinearIndependent ℚ B.col)
    (hc : Cell (lattice B) (3/2) (residual B t a))
    (hp : parity b = parity a) (hle : squared B t b ≤ squared B t a) : b = a := by
  obtain ⟨u, rfl⟩ := same_parity hp
  have hm : -(-point B u) ∈ lattice B := by rw [neg_neg]; exact ⟨u, rfl⟩
  by_cases hz : -point B u = 0
  · apply residual_injective B t hB
    rw [residual_move, neg_eq_zero.mp hz, smul_zero, sub_zero]
  · have hs := inner_strict hc hm hz
    rw [smul_neg, ← sub_eq_add_neg, ← residual_move, norm_residual_sq, norm_residual_sq] at hs
    exact absurd hle (not_le.mpr (by exact_mod_cast hs))

/-- Only hits near the required points are needed, with any number of
additional bad roots and repeated occurrences. -/
def Hits (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (roots : List (Fin n → ℤ)) (R : ℝ) (δ : ℚ) : Prop :=
  ∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) →
    ∃ u, a + 2 • u ∈ roots ∧ ‖point B u‖^2 ≤ R

variable {J : ℕ}

theorem inner_kept (hB : LinearIndependent ℚ B.col)
    (hc : Covers B us R) (hits : Hits B t roots R δ)
    (hcap : (3/4 : ℝ)^J * R < 1 / (denominator B 0 : ℝ)^2)
    (hn : Near B t δ a) (hcell : Cell (lattice B) (3/2) (residual B t a)) :
    a ∈ representatives B t (survivors B t us roots (J+1)) := by
  obtain ⟨u, hm, hsmall⟩ := hits a hn hcell
  have start : residual B t (a + 2 • u) = residual B t a + (2 : ℝ) • point B u := by
    have eq : a + 2 • u = move a (-u) := by
      funext i
      simp [move, two_mul]
      omega
    rw [eq, residual_move, point_neg, smul_neg, sub_neg_eq_add]
  have ha : a ∈ survivors B t us roots (J+1) :=
    List.mem_filterMap.mpr ⟨_, hm, recover_inner hB hc hcell ⟨u, rfl⟩ start hsmall hcap⟩
  obtain ⟨b, hb, hp, le⟩ := represented B t ha
  exact inner_unique hB hcell hp le ▸ hb

/-- Both inclusions and one representative per parity class. In fact the
outer constant is 19/8, stronger than the factor 3 used in (1). -/
theorem sandwich (hB : LinearIndependent ℚ B.col) (hc : Covers B us R)
    (hits : Hits B t roots R δ) (hδ : 0 ≤ δ) (htol : (δ : ℝ) ≤ R)
    (hcap : (3/4 : ℝ)^J * R < 1 / (denominator B 0 : ℝ)^2) :
    let S := output B t us roots (J+1) δ
    (S.map parity).Nodup ∧ (∃ a ∈ S, Closest B t a) ∧
    (∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) → a ∈ S) ∧
    (∀ a ∈ S, Near B t δ a ∧ Cell (lattice B) (19/8) (residual B t a)) := by
  let xs := survivors B t us roots (J+1)
  let ys := representatives B t xs
  obtain ⟨z, hz⟩ := exists_closest B t
  have hn : Near B t δ z := fun w => (hz w).trans (le_add_of_nonneg_right hδ)
  have hz' : z ∈ ys := inner_kept hB hc hits hcap hn (closest_inner hz)
  have eq (a) : a ∈ trim B t δ ys ↔ a ∈ ys ∧ Near B t δ a :=
    mem_trim B t ⟨z, hz', hz⟩
  have sub : (trim B t δ ys).Sublist ys := by
    cases ys with
    | nil => exact List.Sublist.refl _
    | cons b rest => exact List.filter_sublist
  refine ⟨(distinct B t xs).sublist (sub.map parity), ⟨z, (eq z).mpr ⟨hz', hn⟩, hz⟩,
    fun a ha hi => (eq a).mpr ⟨inner_kept hB hc hits hcap ha hi, ha⟩, ?_⟩
  intro a ha
  obtain ⟨hrep, hnear⟩ := (eq a).mp ha
  have hs : a ∈ xs := representatives_subset B t hrep
  obtain ⟨c, _, hok⟩ := List.mem_filterMap.mp hs
  exact ⟨hnear, corrected_outer B t us c hc hok hnear.geometric htol⟩

/-- The cold zero-tolerance specialization recovers exactly all minimizers. -/
theorem exact_cold (hB : LinearIndependent ℚ B.col) (hc : Covers B us R)
    (hits : Hits B t roots R 0) (hr : 0 ≤ R)
    (hcap : (3/4 : ℝ)^J * R < 1 / (denominator B 0 : ℝ)^2) (a : Fin n → ℤ) :
    a ∈ output B t us roots (J+1) 0 ↔ Closest B t a := by
  obtain ⟨_, _, lo, hi⟩ := sandwich hB hc hits le_rfl (by simpa using hr) hcap
  constructor
  · intro ha z
    simpa using (hi a ha).1 z
  · intro h
    exact lo a (fun z => by simpa using h z) (closest_inner h)

end CVP.NearTable
