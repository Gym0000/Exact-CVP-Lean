module

public import CVP.Recombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Counting recombinations and charging block padding

The rectangles are indexed by the parity differences actually reached by
the table. The joint endpoint count pays for every combination, including
combinations of coordinates originating from different pairs.
-/

@[expose] public section
noncomputable section

namespace CVP.Recombination
open Finset CVP.MoveGeometry CVP.Sumset CVP.SameCode
open scoped Pointwise Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

abbrev Entry (L : AddSubgroup E) := Σ _ : E ⧸ L, E × E

def rectangles (L : AddSubgroup E) (U : Finset E) : Finset (Entry L) :=
  (labels L U).sigma fun i => W L U i ×ˢ Z L U i

def area (L : AddSubgroup E) (U : Finset E) : ℕ :=
  ∑ i ∈ labels L U, #(W L U i) * #(Z L U i)

def endpoints (L : AddSubgroup E) (U : Finset E) : Finset E :=
  ((rectangles L U).image fun p => p.2.1 + p.2.2) ∪
  ((rectangles L U).image fun p => p.2.1 - p.2.2)

variable {U V S : Finset E} {L : AddSubgroup E} {i : E ⧸ L} {w z x u v : E} {a D : ℝ}

theorem card_rectangles (L : AddSubgroup E) (U : Finset E) :
    #(rectangles L U) = area L U := by
  simp only [rectangles,area,card_sigma,card_product]

theorem mem_rectangles {p : Entry L} :
    p ∈ rectangles L U ↔ p.1 ∈ labels L U ∧ p.2.1 ∈ W L U p.1 ∧ p.2.2 ∈ Z L U p.1 := by
  rw [rectangles,mem_sigma,mem_product]

theorem endpoint_pair (hw : w ∈ W L U i) (hz : z ∈ Z L U i) :
    w+z ∈ endpoints L U ∧ w-z ∈ endpoints L U := by
  obtain ⟨p,hp,q,hq,hi,_⟩ := mem_W.mp hw
  have label : i ∈ labels L U := hi ▸ mem_labels hp hq
  have h : (⟨i,w,z⟩ : Entry L) ∈ rectangles L U := mem_rectangles.mpr ⟨label,hw,hz⟩
  exact ⟨mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)⟩

theorem mem_endpoints :
    x ∈ endpoints L U ↔
      ∃ i, ∃ w ∈ W L U i, ∃ z ∈ Z L U i, w + z = x ∨ w - z = x := by
  constructor
  · intro hx
    rcases mem_union.mp hx with hp | hp
    · obtain ⟨p,h,rfl⟩ := mem_image.mp hp
      obtain ⟨_,hw,hz⟩ := mem_rectangles.mp h
      exact ⟨_,_,hw,_,hz,Or.inl rfl⟩
    · obtain ⟨p,h,rfl⟩ := mem_image.mp hp
      obtain ⟨_,hw,hz⟩ := mem_rectangles.mp h
      exact ⟨_,_,hw,_,hz,Or.inr rfl⟩
  · rintro ⟨i,w,hw,z,hz,rfl|rfl⟩
    · exact (endpoint_pair hw hz).1
    · exact (endpoint_pair hw hz).2

/-- The original long table embeds in the set of recombined endpoints. -/
theorem subset_endpoints (L : AddSubgroup E) (U : Finset E) : U ⊆ endpoints L U := by
  intro p hp
  obtain ⟨hw,hz⟩ := pieces hp hp (rfl : tag L p p = _)
  exact mem_endpoints.mpr ⟨_,_,hw,_,hz,Or.inl (mid_add ..)⟩

theorem endpoints_translated (tr : ∀ p ∈ U, p - u ∈ L) :
    ∀ x ∈ endpoints L U, x - u ∈ L := by
  intro x hx
  obtain ⟨_,_,hw,_,hz,rfl|rfl⟩ := mem_endpoints.mp hx
  · exact (legal tr hw hz).1
  · exact (legal tr hw hz).2

theorem enlarged (e : Endpoints L U V D a) (tr : ∀ p ∈ U, p - u ∈ L)
    (cell : ∀ p ∈ U, Cell L 3 p) (ha : 0 ≤ a) :
    Endpoints L (endpoints L U) V D (5*a) where
  lower x hx v hv l hl := by
    have hne : U.Nonempty := by
      obtain ⟨_,_,hw,_⟩ := mem_endpoints.mp hx
      obtain ⟨p,hp,_⟩ := mem_W.mp hw
      exact ⟨p,hp⟩
    exact translate_lower e tr hne (endpoints_translated tr x hx) hv l hl
  upper x hx v hv := by
    obtain ⟨_,_,hw,_,hz,rfl|rfl⟩ := mem_endpoints.mp hx
    · exact (energy e tr hw hz hv).1.trans (by linarith)
    · exact (energy e tr hw hz hv).2.trans (by linarith)
  leftCell x hx := by
    obtain ⟨_,_,hw,_,hz,rfl|rfl⟩ := mem_endpoints.mp hx
    · exact (cell_six cell hw hz).1
    · exact (cell_six cell hw hz).2
  rightCell := e.rightCell

/-- Both coordinates and the parity label are determined by the
ordered endpoints. The index in a dependent pair is recovered from z. -/
theorem recombine_injective (L : AddSubgroup E) (U : Finset E) :
    Set.InjOn (fun p : Entry L => (p.2.1 + p.2.2, p.2.1 - p.2.2)) ↑(rectangles L U) := by
  rintro ⟨i,w,z⟩ hi ⟨j,w',z'⟩ hj he
  have h₁ : w + z = w' + z' := congrArg Prod.fst he
  have h₂ : w - z = w' - z' := congrArg Prod.snd he
  have ew : w = w' := by
    calc
      _ = mid (w+z) (w-z) := by unfold mid; module
      _ = mid (w'+z') (w'-z') := by rw [h₁,h₂]
      _ = _ := by unfold mid; module
  subst w'
  have ez := add_left_cancel h₁
  subst z'
  have eij : i = j := (Z_tag (mem_rectangles.mp hi).2.2).symm.trans
    (Z_tag (mem_rectangles.mp hj).2.2)
  subst j
  rfl

theorem area_le_sq (L : AddSubgroup E) (U : Finset E) :
    area L U ≤ #(endpoints L U)^2 := by
  rw [← card_rectangles,sq,← card_product]
  refine card_le_card_of_injOn _ ?_ (recombine_injective L U)
  intro p hp
  obtain ⟨_,hw,hz⟩ := mem_rectangles.mp hp
  exact mem_product.mpr (endpoint_pair hw hz)

variable {n F : ℕ}

/-- The full area estimate, in natural numbers. No nonzero divisor is
required. The short-vector cover is shared with the signed-sums calls. -/
theorem area_bound (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L U V D a) (tr : ∀ p ∈ U, p - u ∈ L)
    (tv : ∀ y ∈ V, y - v ∈ L) (cell : ∀ p ∈ U, Cell L 3 p)
    (short : ShortCover L a F S) (ha : 0 ≤ a) :
    area L U * #V ^ 2 ≤ (2^n * F^2)^2 := by
  have upper := one_count B hB (enlarged e tr cell ha) short ha (endpoints_translated tr) tv
  refine (Nat.mul_le_mul_right (#V^2) (area_le_sq L U)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left upper 2

/-- Every original ordered pair has its own preimage in a rectangle.
This lower bound also detects accidental removal of diagonal pairs. -/
theorem card_sq_le_area (L : AddSubgroup E) (U : Finset E) : #U ^ 2 ≤ area L U := by
  rw [sq,← card_product,← card_rectangles]
  let f : E × E → Entry L := fun p => ⟨tag L p.1 p.2, mid p.1 p.2, diff p.1 p.2⟩
  let g : Entry L → E × E := fun p => (p.2.1+p.2.2,p.2.1-p.2.2)
  have left : Function.LeftInverse g f := by
    rintro ⟨p,q⟩
    exact Prod.ext (mid_add p q) (mid_sub p q)
  refine card_le_card_of_injOn f ?_ left.injective.injOn
  intro p hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact mem_rectangles.mpr ⟨mem_labels hx hy,pieces hx hy rfl⟩

end CVP.Recombination
