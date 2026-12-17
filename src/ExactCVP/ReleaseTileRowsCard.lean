import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseMeter

/-!
# From integer rows to geometric cardinalities

The two projections of an ordered pair have different fibers. We compare
each integer table to its own geometric image, retaining the source pair
as payload. The seed need not occur, so the identities include empty groups.
-/

namespace CVPRelease.TileRows

open Spec Twice CVP.FixedMoves CVP.ListCard Finset
open CVP.Recombination (group)
open CVPBase.Distance (denominator denominator_pos)

variable {m n : ℕ} {α β : Type}

/-- Reordering the input can change the retained payload of a tie, but
the distinct integer rows still agree up to a permutation. -/
theorem kept_values_perm (f : α → Fin m → ℤ) {ps qs : List α}
    (same : ∀ p, p ∈ ps ↔ p ∈ qs) :
    ((keepRows f ps).map f).Perm ((keepRows f qs).map f) := by
  apply (List.perm_ext_iff_of_nodup (keepRows_unique f ps) (keepRows_unique f qs)).mpr
  intro v
  simp only [map_keepRows, List.mem_dedup, List.mem_map, same]

theorem kept_length_eq (f : α → Fin m → ℤ) {ps qs : List α}
    (same : ∀ p, p ∈ ps ↔ p ∈ qs) :
    (keepRows f ps).length = (keepRows f qs).length := by
  simpa only [List.length_map] using (kept_values_perm f same).length_eq

/-- Count a finset by a duplicate-free list of its values. -/
theorem card_of_map [DecidableEq β] (s : Finset β) (ps : List α) (g : α → β)
    (nd : (ps.map g).Nodup) (mem : ∀ x, x ∈ s ↔ ∃ p ∈ ps, g p = x) :
    #s = ps.length := by
  have eq : s = (ps.map g).toFinset := by
    ext x
    rw [List.mem_toFinset, List.mem_map, mem]
  rw [eq, List.toFinset_card_of_nodup nd, List.length_map]

/-- Equality of the row keys must identify exactly the geometric fibers.
No injectivity on the original payloads is required. -/
theorem card_of_keepRows [DecidableEq β] (s : Finset β) (ps : List α)
    (f : α → Fin m → ℤ) (g : α → β)
    (eq : ∀ p q, f p = f q ↔ g p = g q)
    (mem : ∀ x, x ∈ s ↔ ∃ p ∈ ps, g p = x) :
    #s = (keepRows f ps).length := by
  have nd := keepRows_unique f ps
  apply card_of_map s (keepRows f ps) g
  · exact (nd.of_map f).map_on fun p hp q hq e =>
      List.inj_on_of_nodup_map nd hp hq ((eq p q).mpr e)
  · intro x
    rw [mem]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hi⟩ := keepRows_cover f hp
      exact ⟨_, List.get_mem _ i, (eq _ p).mp hi⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, keepRows_subset f ps hp, rfl⟩

/-- A single nonzero scale preserves and reflects row equality. -/
theorem scaled_eq_iff {s : ℝ} (hs : s ≠ 0)
    {f : α → Fin m → ℤ} {g : α → Ambient m}
    (scale : ∀ p i, (f p i : ℝ) = s * g p i) (p q : α) :
    f p = f q ↔ g p = g q := by
  constructor
  · intro e
    apply PiLp.ext
    intro i
    apply mul_left_cancel₀ hs
    rw [← scale, ← scale, e]
  · intro e
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [scale, scale, e]

variable (B : Basis m n) {t t₁ t₂ : Fin m → ℚ} (h : Coeff n)
  {xs : List (Coeff n)}

theorem midRow_eq_iff (place : Placement t t₁ t₂) (p q : Pair n) :
    (prepare B t t₁ t₂).midRow h p = (prepare B t t₁ t₂).midRow h q ↔
      W B t₁ h p.1 p.2 = W B t₁ h q.1 q.2 := by
  have hd := denominator_pos B t
  exact scaled_eq_iff (s := 2 * (denominator B t : ℝ))
    (f := (prepare B t t₁ t₂).midRow h) (g := fun r => W B t₁ h r.1 r.2)
    (by positivity) (fun r => W'_real B h place r.1 r.2) p q

theorem diffRow_eq_iff (t t₁ t₂ : Fin m → ℚ) (p q : Pair n) :
    (prepare B t t₁ t₂).diffRow p = (prepare B t t₁ t₂).diffRow q ↔
      Z B t₁ h p.1 p.2 = Z B t₁ h q.1 q.2 := by
  have hd := denominator_pos B t
  exact scaled_eq_iff (s := 2 * (denominator B t : ℝ))
    (f := (prepare B t t₁ t₂).diffRow) (g := fun r => Z B t₁ h r.1 r.2)
    (by positivity) (fun r => Z'_real B h r.1 r.2) p q

theorem X_injective (s : Fin m → ℚ) (ind : LinearIndependent ℚ B.col) :
    Function.Injective (X B s h) := by
  intro a b e
  rw [X_residual, X_residual] at e
  exact residual_injective B _ ind e

/-- Distinct coefficients suffice, even if their parities repeat. -/
theorem residuals_card_of_nodup (s : Fin m → ℚ) (ind : LinearIndependent ℚ B.col)
    (nd : xs.Nodup) : #(residuals B s xs) = xs.length := by
  rw [residuals, List.toFinset_card_of_nodup (nd.map (residual_injective B s ind)),
    List.length_map]

theorem pairs_nodup (nd : xs.Nodup) (d : Coeff n) : (pairs xs d).Nodup :=
  (nd.product nd).filter _

open scoped Classical

/-- The raw count is the number of ordered pairs, before either deduplication. -/
theorem group_card (s : Fin m → ℚ) (ind : LinearIndependent ℚ B.col)
    (nd : xs.Nodup) (a a' : Coeff n) :
    #(group (groupOf B) (residuals B (shifted B s h) xs) (groupTag B s h a a')) =
      (pairs xs (label a a')).length := by
  have inj := X_injective B h s ind
  apply card_of_map _ _ (Prod.map (X B s h) (X B s h))
    ((pairs_nodup nd _).map (inj.prodMap inj))
  rintro ⟨x,y⟩
  simp only [mem_group_iff B s h ind, Prod.map, Prod.mk.injEq]

/-- Midpoint ties are collapsed using exactly the cleared midpoint table. -/
theorem W_card (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (xs : List (Coeff n)) (a a' : Coeff n) :
    #(CVP.Recombination.W (groupOf B) (residuals B (shifted B t₁ h) xs)
      (groupTag B t₁ h a a')) =
      (keepRows ((prepare B t t₁ t₂).midRow h) (pairs xs (label a a'))).length :=
  card_of_keepRows _ _ _ (fun p => W B t₁ h p.1 p.2)
    (midRow_eq_iff B h place) (fun _ => mem_W_iff B t₁ h ind)

/-- The half-difference table has its own representatives and cardinality.
This equality does not depend on the placement. -/
theorem Z_card (t t₁ t₂ : Fin m → ℚ) (ind : LinearIndependent ℚ B.col)
    (xs : List (Coeff n)) (a a' : Coeff n) :
    #(CVP.Recombination.Z (groupOf B) (residuals B (shifted B t₁ h) xs)
      (groupTag B t₁ h a a')) =
      (keepRows (prepare B t t₁ t₂).diffRow (pairs xs (label a a'))).length :=
  card_of_keepRows _ _ _ (fun p => Z B t₁ h p.1 p.2)
    (diffRow_eq_iff B h t t₁ t₂) (fun _ => mem_Z_iff B t₁ h ind)

/-- One statement for the three empirical counts of a reference group. -/
theorem row_counts (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (nd : xs.Nodup) (a a' : Coeff n) :
    let U := residuals B (shifted B t₁ h) xs
    let C := prepare B t t₁ t₂
    let i := groupTag B t₁ h a a'
    let ps := pairs xs (label a a')
    (CVP.Recombination.W (groupOf B) U i).card = (keepRows (C.midRow h) ps).length ∧
    (CVP.Recombination.Z (groupOf B) U i).card = (keepRows C.diffRow ps).length ∧
    (group (groupOf B) U i).card = ps.length :=
  ⟨W_card B h place ind xs a a', Z_card B h t t₁ t₂ ind xs a a',
    group_card B h t₁ ind nd a a'⟩

/-- An arbitrary second list can also be deduplicated by its actual integer
rows. For the ordinary rectangle the list is already duplicate-free. -/
theorem V_card (place : Placement t t₁ t₂) (ys : List (Coeff n)) :
    #(residuals B (shifted B t₂ h) ys) =
      (keepRows ((prepare B t t₁ t₂).V' h) ys).length := by
  have hd := denominator_pos B t
  apply card_of_keepRows _ _ _ (X B t₂ h) _ (fun _ => mem_shifted B t₂ h)
  exact scaled_eq_iff (s := 2 * (denominator B t : ℝ))
    (by positivity) (V'_real B h place)

#print axioms kept_values_perm
#print axioms kept_length_eq
#print axioms card_of_map
#print axioms card_of_keepRows
#print axioms scaled_eq_iff
#print axioms midRow_eq_iff
#print axioms diffRow_eq_iff
#print axioms X_injective
#print axioms residuals_card_of_nodup
#print axioms pairs_nodup
#print axioms group_card
#print axioms W_card
#print axioms Z_card
#print axioms row_counts
#print axioms V_card

end CVPRelease.TileRows
