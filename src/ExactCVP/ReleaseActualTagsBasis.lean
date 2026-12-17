import ExactCVP.ReleaseActualTagsInput
import ExactCVP.ReleaseGrid
import ExactCVP.ReleaseLists

/-!
# Two transversals of the lattice modulo its double

The map to intrinsic tags is used to reindex probabilities. Its forward map
is fixed by the subgroup and the input matrix, even before independence is
assumed. Independence makes the input digits a second transversal.
-/

noncomputable section
namespace CVPRelease.ActualTags

open Spec CVP CVP.ListCard CVP.FixedMoves CVP.ParityMass CVP.ParityMass.Discrete
open GDD.Prob
open scoped ENNReal

variable {p n : ℕ} (B : Basis p n)

/-- The actual point obtained by summing the selected columns. -/
def inputRep (w : Fin n → Bool) : groupOf B :=
  ⟨point B (bitLift w), bitLift w, rfl⟩

theorem input_rank (ind : LinearIndependent ℚ B.col) : rank (groupOf B) = n := by
  obtain ⟨c, _⟩ := Grid.matrix_coords B ind
  exact Grid.rank_of_coords _ c

private theorem reindex_representatives {G I J : Type*} [AddCommGroup G] {r : J → G}
    (e : I ≃ J) (hr : Representatives 2 r) : Representatives 2 (r ∘ e) := by
  unfold Representatives at hr ⊢
  exact Function.Bijective.comp hr (Equiv.prodCongr e (Equiv.refl G)).bijective

/-- Every lattice element has a unique binary column sum and a unique carry in the lattice. -/
theorem input_representatives (ind : LinearIndependent ℚ B.col) :
    Representatives 2 (inputRep B) := by
  obtain ⟨c, hc⟩ := Grid.matrix_coords B ind
  let e : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
    Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm
  have digit (w : Fin n → Bool) : inputRep B w = digits c 2 (e w) := by
    apply Subtype.ext
    change point B (bitLift w) = (c.symm (fun i => ((e w i).val : ℤ)) : Ambient p)
    rw [hc]
    congr 1
    funext i
    change (bif w i then (1 : ℤ) else 0) = ((finTwoEquiv.symm (w i)).val : ℤ)
    cases w i <;> rfl
  rw [show inputRep B = digits c 2 ∘ e from funext digit]
  exact reindex_representatives e (digits_representatives c (by decide))

/-- The analysis label is taken *after* embedding the true column sum in the lattice. -/
def toTag (w : Fin n → Bool) : Tag (groupOf B) :=
  (Discrete.split (groupOf B) (inputRep B w)).1

/-- The integral offset between the two half-shifts. -/
def carry (w : Fin n → Bool) : groupOf B :=
  (Discrete.split (groupOf B) (inputRep B w)).2

theorem input_decomposition (w : Fin n → Bool) :
    inputRep B w = representative (groupOf B) (toTag B w) + (2 : ℕ) • carry B w :=
  (split_eq (groupOf B) _).symm

/-- The match is characterized solely by congruence modulo twice the image lattice. -/
theorem toTag_eq_iff (w : Fin n → Bool) (j : Tag (groupOf B)) :
    toTag B w = j ↔
      ∃ k : groupOf B, inputRep B w = representative (groupOf B) j + (2 : ℕ) • k := by
  constructor
  · rintro rfl
    exact ⟨carry B w, input_decomposition B w⟩
  · rintro ⟨k, hk⟩
    have he : (toTag B w, carry B w) = (j, k) :=
      (representatives (groupOf B)).injective ((input_decomposition B w).symm.trans hk)
    exact congrArg Prod.fst he

/-- This bijection does not identify the two integral coordinate systems. -/
theorem toTag_bijective (ind : LinearIndependent ℚ B.col) :
    Function.Bijective (toTag B) := by
  have rep := input_representatives B ind
  constructor
  · intro w v eq
    have he : (w, carry B v) = (v, carry B w) := by
      apply rep.injective
      change inputRep B w + (2 : ℕ) • carry B v = inputRep B v + (2 : ℕ) • carry B w
      rw [input_decomposition B w, input_decomposition B v, eq, add_right_comm]
    exact congrArg Prod.fst he
  · intro j
    obtain ⟨⟨w,k⟩, hk⟩ := rep.surjective (representative (groupOf B) j)
    change inputRep B w + (2 : ℕ) • k = representative (groupOf B) j at hk
    refine ⟨w, (toTag_eq_iff B w j).mpr ⟨-k, ?_⟩⟩
    rw [← hk, smul_neg, add_neg_cancel_right]

/-- The permutation of labels, including in rank zero. -/
def tagEquiv (ind : LinearIndependent ℚ B.col) :
    (Fin n → Bool) ≃ Tag (groupOf B) :=
  Equiv.ofBijective (toTag B) (toTag_bijective B ind)

/-- The exact law of the label from n successive independent fair coins. -/
theorem fairBits_map (ind : LinearIndependent ℚ B.col) :
    (Draw.fairBits n).map (toTag B) = Poisson.uniform (Tag (groupOf B)) := by
  rw [Draw.fairBits_uniform]
  exact Draw.uniform_map_equiv (tagEquiv B ind)

theorem tag_mass (ind : LinearIndependent ℚ B.col) (j : Tag (groupOf B)) :
    (Draw.fairBits n).map (toTag B) j = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [fairBits_map B ind, Poisson.uniform, PMF.ofFintype_apply, card_tags, input_rank B ind,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Counting any family of intrinsic tags is exact on the original coin space. -/
theorem tag_event (ind : LinearIndependent ℚ B.col) (S : Finset (Tag (groupOf B))) :
    eventProb (Draw.fairBits n) {w | toTag B w ∈ S} =
      (S.card : ℝ) / Fintype.card (Tag (groupOf B)) := by
  change eventProb _ (toTag B ⁻¹' (S : Set _)) = _
  rw [← eventProb_map, fairBits_map B ind, Front.uniform_finset]

#print axioms inputRep
#print axioms input_rank
#print axioms input_representatives
#print axioms toTag
#print axioms carry
#print axioms input_decomposition
#print axioms toTag_eq_iff
#print axioms toTag_bijective
#print axioms tagEquiv
#print axioms fairBits_map
#print axioms tag_mass
#print axioms tag_event

end CVPRelease.ActualTags
