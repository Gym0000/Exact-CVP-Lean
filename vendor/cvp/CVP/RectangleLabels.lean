module

public import CVP.Recombination
public import CVP.AffineHash
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Module

/-!
# Selecting rectangles by one binary hash

Quotient-valued group labels are used only in the proof. In the table,
a record is keyed by the binary coefficients of its difference from a
chosen origin. Pairing two affine buckets tests exactly the intended
condition on the parity difference.
-/

@[expose] public section
noncomputable section
namespace CVP.Recombination

open Finset CVP.BinaryFiber CVP.Sumset
open scoped Pointwise Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n k : ℕ}

section Coordinates
variable (L : AddSubgroup E) (e : L ≃+ (Fin n → ℤ))

def digits : L →+ (Fin n → Bit) where
  toFun x j := (e x j : Bit)
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp

omit [InnerProductSpace ℝ E] in
theorem digits_zero_iff (x : L) :
    digits L e x = 0 ↔ ∃ y : L, x = y+y := by
  constructor
  · intro hx
    have even (j : Fin n) : (2:ℤ) ∣ e x j := by
      have zero : (e x j : ZMod 2) = 0 := congrFun hx j
      simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp zero
    choose f hf using even
    refine ⟨e.symm f, e.injective ?_⟩
    rw [map_add,e.apply_symm_apply]
    funext j
    rw [Pi.add_apply,hf j,two_mul]
  · rintro ⟨y,rfl⟩
    rw [map_add,ZModModule.add_self]

def classOf (x : L) : E ⧸ L := QuotientAddGroup.mk' L ((1/2:ℝ) • (x:E))

theorem digits_eq_iff (x y : L) :
    digits L e x = digits L e y ↔ classOf L x = classOf L y := by
  rw [← sub_eq_zero, ← map_sub, digits_zero_iff, classOf, classOf,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_iff_sub_mem, ← smul_sub]
  constructor
  · rintro ⟨z,h⟩
    have eq : (x:E)-y = (z:E)+z := congrArg Subtype.val h
    rw [eq,show (1/2:ℝ) • ((z:E)+z) = z by module]
    exact z.property
  · intro h
    refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
    simp only [AddSubgroup.coe_sub,AddSubgroup.coe_add]
    module

/-- Values off the image of the parity subgroup are never queried. -/
def tagCode (i : E ⧸ L) : Fin n → Bit :=
  if h : ∃ x, classOf L x = i then digits L e h.choose else 0

theorem tagCode_class (x : L) :
    tagCode L e (classOf L x) = digits L e x := by
  have h : ∃ y, classOf L y = classOf L x := ⟨x,rfl⟩
  rw [tagCode,dite_eq_left h]
  exact (digits_eq_iff L e _ _).mpr h.choose_spec

/-- Select exactly the occupied labels sent to the common offset. -/
def selected (U : Finset E) (φ : Maps k n × (Fin k → Bit)) : Finset (E ⧸ L) :=
  (labels L U).filter fun i => φ.1.mulVec (tagCode L e i) = φ.2

end Coordinates

variable {L : AddSubgroup E} (e : L ≃+ (Fin n → ℤ)) {u p q : E}
    {U : Finset E} {i j : E ⧸ L}

theorem tagCode_sub (hp : p-u ∈ L) (hq : q-u ∈ L) :
    tagCode L e (tag L p q) = digits L e ⟨_,hp⟩ - digits L e ⟨_,hq⟩ := by
  rw [← map_sub, ← tagCode_class]
  change tagCode L e (tag L p q) =
    tagCode L e (QuotientAddGroup.mk' L ((1/2:ℝ) • ((p-u) - (q-u))))
  rw [sub_sub_sub_cancel_right]
  rfl

theorem tagCode_injective (tr : ∀ x ∈ U, x-u ∈ L) :
    Set.InjOn (tagCode L e) (labels L U : Set (E ⧸ L)) := by
  have rep (l : E ⧸ L) (hl : l ∈ labels L U) : ∃ x, classOf L x = l := by
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hl
    obtain ⟨hp,hq⟩ := mem_product.mp h
    have hdiff : p-q ∈ L := by
      simpa only [sub_sub_sub_cancel_right] using L.sub_mem (tr p hp) (tr q hq)
    exact ⟨⟨_,hdiff⟩,rfl⟩
  intro i hi j hj eq
  obtain ⟨x,rfl⟩ := rep _ hi
  obtain ⟨y,rfl⟩ := rep _ hj
  rw [tagCode_class,tagCode_class] at eq
  exact (digits_eq_iff L e _ _).mp eq

/-- The coefficient of the chosen origin cancels on every pair. This is the
bucket lookup condition for the actual selection on occupied groups. -/
theorem bucket_iff (tr : ∀ x ∈ U, x-u ∈ L) (hp : p ∈ U) (hq : q ∈ U)
    (φ : Maps k n × (Fin k → Bit)) :
    tag L p q ∈ selected L e U φ ↔
      φ.1.mulVec (digits L e ⟨_,tr p hp⟩) =
        φ.1.mulVec (digits L e ⟨_,tr q hq⟩) + φ.2 := by
  rw [selected,mem_filter,and_iff_right (mem_labels hp hq),
    tagCode_sub e (tr p hp) (tr q hq),Matrix.mulVec_sub,sub_eq_iff_eq_add']

variable [DecidableEq E]

/-- Counting all uniformly random matrix and offset pairs, at least half
select some full rectangle containing the prescribed point. -/
theorem selected_contains_half (hU : ParityTable L u U) (hp : p ∈ U) (sz : 2^k ≤ #U) :
    Fintype.card (Maps k n × (Fin k → Bit)) ≤
      2 * (univ.filter (fun φ : Maps k n × (Fin k → Bit) =>
        ∃ i ∈ selected L e U φ, p ∈ W L U i + Z L U i)).card := by
  have distinct : Function.Injective (fun q : U => tagCode L e (tag L p q.val)) := by
    intro a b eq
    exact partner_injective hU p (tagCode_injective e hU.translated
      (mem_labels hp a.property) (mem_labels hp b.property) eq)
  have good := AffineHash.many (r := k) _ distinct ((Fintype.card_coe U).symm ▸ sz)
  refine good.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro φ hφ
  obtain ⟨q,hq⟩ := (mem_filter.mp hφ).2
  have hit : tag L p q.val ∈ selected L e U φ :=
    mem_filter.mpr ⟨mem_labels hp q.property,hq⟩
  obtain ⟨i,hi,_,h⟩ := selected_contains hp q.property hit
  exact mem_filter.mpr ⟨mem_univ _,i,hi,h⟩

end CVP.Recombination
