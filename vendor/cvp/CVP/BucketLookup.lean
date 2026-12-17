module

public import CVP.RectangleWork

/-! # Integer-key lookup counts for selected ordered pairs -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace CVP.CompatibleBuckets

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
variable (U : Finset α) (f g : α → κ)

def active : Finset κ :=
  U.image f

def bucketPairs : Finset (α × α) :=
  (active U f).biUnion fun c =>
    (U.filter fun x => f x = c) ×ˢ
    (U.filter fun y => g y = c)

theorem matches_eq_filter :
    bucketPairs U f g =
      (U ×ˢ U).filter (fun p => f p.1 = g p.2) := by
  ext ⟨x, y⟩
  simp only [bucketPairs, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_filter]
  constructor
  · rintro ⟨c, _, ⟨hx, hfx⟩, hy, hgy⟩
    exact ⟨⟨hx, hy⟩, hfx.trans hgy.symm⟩
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    exact ⟨f x, Finset.mem_image_of_mem f hx,
      ⟨hx, rfl⟩, hy, hxy.symm⟩

theorem card_matches :
    (bucketPairs U f g).card =
      ∑ c ∈ active U f,
        (U.filter fun x => f x = c).card *
        (U.filter fun y => g y = c).card := by
  unfold bucketPairs
  rw [Finset.card_biUnion]
  · simp only [Finset.card_product]
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro p ha hb
    simp only [Finset.mem_product, Finset.mem_filter] at ha hb
    exact hab (ha.1.2.symm.trans hb.1.2)

theorem card_filter_eq_sum :
    ((U ×ˢ U).filter (fun p => f p.1 = g p.2)).card =
      ∑ c ∈ active U f,
        (U.filter fun x => f x = c).card *
        (U.filter fun y => g y = c).card := by
  rw [← matches_eq_filter]
  exact card_matches U f g

variable {ι : Type*} [DecidableEq ι]

theorem sum_eq_sum_actual_label_fibers (label : α × α → ι) :
    (∑ c ∈ active U f,
        (U.filter fun x => f x = c).card *
        (U.filter fun y => g y = c).card) =
      ∑ l ∈ (bucketPairs U f g).image label,
        ((bucketPairs U f g).filter fun p => label p = l).card := by
  rw [← card_matches]
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp
  exact Finset.mem_image_of_mem label hp

end CVP.CompatibleBuckets

namespace CVP.Recombination
open Finset CompatibleBuckets BinaryFiber
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n k : ℕ} {L : AddSubgroup E} {U : Finset E} {u : E}

/-- Only entries of the translated table need a coordinate key. -/
def lookupKey (e : L ≃+ (Fin n → ℤ)) (u : E) (φ : Draw k n) (p : E) : Fin k → Bit :=
  if hp : p-u ∈ L then φ.1.mulVec (digits L e ⟨_,hp⟩) else 0

variable [DecidableEq E]

/-- The lookup count, with multiplicity, is exactly the number used by the
orientation cost bound. Only occupied buckets of the first table are scanned. -/
theorem lookup_count (e : L ≃+ (Fin n → ℤ)) (φ : Draw k n) (tr : ∀ p ∈ U, p-u ∈ L) :
    let f := lookupKey e u φ
    (∑ c ∈ active U f, #(U.filter fun x => f x = c) *
      #(U.filter fun y => f y + φ.2 = c)) =
      ∑ i ∈ selected L e U φ, #(group L U i) := by
  intro f
  let g := fun p => f p + φ.2
  let tag' : E × E → E ⧸ L := fun x => tag L x.1 x.2
  have hm (p q : E) : (p,q) ∈ CompatibleBuckets.bucketPairs U f g ↔
      p ∈ U ∧ q ∈ U ∧ tag L p q ∈ selected L e U φ := by
    rw [matches_eq_filter,mem_filter,mem_product,and_assoc]
    by_cases hp : p ∈ U
    · by_cases hq : q ∈ U
      · simp only [hp,hq,true_and,bucket_iff e tr hp hq φ,f,g,lookupKey,
          dite_eq_left (tr p hp),dite_eq_left (tr q hq)]
      · simp [hq]
    · simp [hp]
  rw [← card_matches U f g, card_eq_sum_card_fiberwise
    (t := selected L e U φ) (f := tag') (by rintro ⟨p,q⟩ h; exact ((hm p q).mp h).2.2)]
  refine sum_congr rfl fun i hi => congrArg card ?_
  ext ⟨p,q⟩
  simp only [mem_filter,hm,tag',mem_group]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.symm ▸ hi⟩,h.2.2⟩⟩

end CVP.Recombination
