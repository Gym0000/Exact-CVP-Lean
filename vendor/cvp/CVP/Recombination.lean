module

public import CVP.SameCode
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Rectangles indexed by parity differences

The label of an ordered pair is its half-difference modulo the original
lattice. This realizes the difference modulo twice the lattice without
choosing any basis. The two coordinate sets are deduplicated independently.
-/

@[expose] public section
noncomputable section

namespace CVP.Recombination

open Finset CVP.MoveGeometry CVP.Sumset CVP.SameCode
open scoped Pointwise InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mid (p q : E) := (1/2:ℝ) • (p + q)
def diff (p q : E) := (1/2:ℝ) • (p - q)
def tag (L : AddSubgroup E) (p q : E) : E ⧸ L := QuotientAddGroup.mk' L (diff p q)

theorem mid_add (p q : E) : mid p q + diff p q = p := by
  unfold mid diff
  module

theorem mid_sub (p q : E) : mid p q - diff p q = q := by
  unfold mid diff
  module

variable {L : AddSubgroup E} {u p q : E} {U : Finset E}

/-- The partners of any fixed point supply distinct labels. -/
theorem partner_injective (hU : ParityTable L u U) (p : E) :
    Function.Injective (fun q : U => tag L p q.val) := by
  intro x y he
  have hl : diff p y - diff p x ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
  apply Subtype.ext
  refine hU.separated x x.property y y.property _ hl ?_
  rw [two_nsmul]
  unfold diff
  module

def labels (L : AddSubgroup E) (U : Finset E) : Finset (E ⧸ L) :=
  (U ×ˢ U).image fun p => tag L p.1 p.2

def group (L : AddSubgroup E) (U : Finset E) (i : E ⧸ L) : Finset (E × E) :=
  (U ×ˢ U).filter fun p => tag L p.1 p.2 = i

variable {i j : E ⧸ L}

theorem mem_group : (p,q) ∈ group L U i ↔ p ∈ U ∧ q ∈ U ∧ tag L p q = i := by
  simp only [group,mem_filter,mem_product,and_assoc]

theorem mem_labels (hp : p ∈ U) (hq : q ∈ U) : tag L p q ∈ labels L U :=
  mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

theorem label_iff : i ∈ labels L U ↔ (group L U i).Nonempty := by
  rw [labels, mem_image, group]
  exact ⟨fun ⟨y,hy,h⟩ => ⟨y,mem_filter.mpr ⟨hy,h⟩⟩, fun ⟨y,hy⟩ =>
    ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩⟩

variable [DecidableEq E]

def W (L : AddSubgroup E) (U : Finset E) (i : E ⧸ L) : Finset E :=
  (group L U i).image fun x => mid x.1 x.2

def Z (L : AddSubgroup E) (U : Finset E) (i : E ⧸ L) : Finset E :=
  (group L U i).image fun x => diff x.1 x.2

variable {w z : E}

theorem mem_W : w ∈ W L U i ↔ ∃ p ∈ U, ∃ q ∈ U, tag L p q = i ∧ mid p q = w := by
  constructor
  · rintro hw
    obtain ⟨⟨p,q⟩,h,e⟩ := mem_image.mp hw
    obtain ⟨hp,hq,hi⟩ := mem_group.mp h
    exact ⟨p,hp,q,hq,hi,e⟩
  · rintro ⟨p,hp,q,hq,hi,e⟩
    exact mem_image.mpr ⟨(p,q),mem_group.mpr ⟨hp,hq,hi⟩,e⟩

theorem mem_Z : z ∈ Z L U i ↔ ∃ p ∈ U, ∃ q ∈ U, tag L p q = i ∧ diff p q = z := by
  constructor
  · rintro hz
    obtain ⟨⟨p,q⟩,h,e⟩ := mem_image.mp hz
    obtain ⟨hp,hq,hi⟩ := mem_group.mp h
    exact ⟨p,hp,q,hq,hi,e⟩
  · rintro ⟨p,hp,q,hq,hi,e⟩
    exact mem_image.mpr ⟨(p,q),mem_group.mpr ⟨hp,hq,hi⟩,e⟩

theorem pieces (hp : p ∈ U) (hq : q ∈ U) (h : tag L p q = i) :
    mid p q ∈ W L U i ∧ diff p q ∈ Z L U i :=
  ⟨mem_W.mpr ⟨p,hp,q,hq,h,rfl⟩, mem_Z.mpr ⟨p,hp,q,hq,h,rfl⟩⟩

theorem nonempty (h : i ∈ labels L U) : (W L U i).Nonempty ∧ (Z L U i).Nonempty :=
  ⟨(label_iff.mp h).image _, (label_iff.mp h).image _⟩

/-- The first component of a selected ordered pair can be recovered
from the two independent coordinate tables. -/
theorem selected_contains {S : Finset (E ⧸ L)} (hp : p ∈ U) (hq : q ∈ U)
    (hs : tag L p q ∈ S) :
    ∃ i ∈ S, i ∈ labels L U ∧ p ∈ W L U i + Z L U i := by
  obtain ⟨hw,hz⟩ := pieces hp hq (rfl : tag L p q = _)
  exact ⟨_,hs,mem_labels hp hq,mem_add.mpr ⟨_,hw,_,hz,mid_add p q⟩⟩

/-- The sum determines its group since both endpoints lie in one translate. -/
theorem W_tag (tr : ∀ x ∈ U, x - u ∈ L) (hw : w ∈ W L U i) :
    QuotientAddGroup.mk' L (w-u) = i := by
  obtain ⟨p,_,q,hq,h,rfl⟩ := mem_W.mp hw
  rw [← h]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [sub_right_comm, mid_sub]
  exact tr _ hq

theorem Z_tag (hz : z ∈ Z L U i) : QuotientAddGroup.mk' L z = i := by
  obtain ⟨p,_,q,_,h,rfl⟩ := mem_Z.mp hz
  exact h

/-- Opposite endpoints stay in the original translate even when the
two chosen coordinates came from different ordered pairs. -/
theorem legal (tr : ∀ x ∈ U, x - u ∈ L) (hw : w ∈ W L U i) (hz : z ∈ Z L U i) :
    w + z - u ∈ L ∧ w - z - u ∈ L := by
  obtain ⟨p,hp,q,hq,h,rfl⟩ := mem_W.mp hw
  have he := (Z_tag hz).trans h.symm
  have e : z - diff p q ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp he
  constructor
  · rw [show mid p q + z - u = p - u + (z - diff p q) by
      conv_rhs => lhs; lhs; rw [← mid_add p q]
      abel]
    exact L.add_mem (tr _ hp) e
  · rw [show mid p q - z - u = q - u - (z - diff p q) by
      conv_rhs => lhs; lhs; rw [← mid_sub p q]
      abel]
    exact L.sub_mem (tr _ hq) e

/-- Adding a point of a second translate yields a legal candidate. -/
theorem legal_sum {v t y : E} (tr : ∀ x ∈ U, x - u ∈ L)
    (hw : w ∈ W L U i) (hz : z ∈ Z L U i) (hy : y - v ∈ L) (ht : u + v - t ∈ L) :
    w + z + y - t ∈ L := by
  have h := L.add_mem (L.add_mem (legal tr hw hz).1 hy) ht
  rwa [show w+z-u+(y-v)+(u+v-t) = w+z+y-t by abel] at h

/-- A midpoint is witnessed by a complete original pair. -/
theorem partner_W (hw : w ∈ W L U i) :
    ∃ z ∈ Z L U i, w + z ∈ U ∧ w - z ∈ U := by
  obtain ⟨p,hp,q,hq,hi,rfl⟩ := mem_W.mp hw
  exact ⟨_,(pieces hp hq hi).2, by rwa [mid_add], by rwa [mid_sub]⟩

theorem partner_Z (hz : z ∈ Z L U i) :
    ∃ w ∈ W L U i, w + z ∈ U ∧ w - z ∈ U := by
  obtain ⟨p,hp,q,hq,hi,rfl⟩ := mem_Z.mp hz
  exact ⟨_,(pieces hp hq hi).1, by rwa [mid_add], by rwa [mid_sub]⟩

private theorem mid_cell (cell : ∀ x ∈ U, Cell L 3 x) (hw : w ∈ W L U i) :
    Cell L 3 w := by
  obtain ⟨p,hp,q,hq,_,rfl⟩ := mem_W.mp hw
  intro l hl
  rw [mid,real_inner_smul_left,inner_add_left]
  linarith only [cell p hp l hl,cell q hq l hl]

private theorem diff_cell (cell : ∀ x ∈ U, Cell L 3 x) (hz : z ∈ Z L U i) :
    Cell L 3 z := by
  obtain ⟨p,hp,q,hq,_,rfl⟩ := mem_Z.mp hz
  intro l hl
  have h := cell q hq (-l) (L.neg_mem hl)
  rw [norm_neg,inner_neg_right] at h
  rw [diff,real_inner_smul_left,inner_sub_left]
  linarith only [cell p hp l hl,h]

theorem cell_six (cell : ∀ x ∈ U, Cell L 3 x)
    (hw : w ∈ W L U i) (hz : z ∈ Z L U i) :
    Cell L 6 (w+z) ∧ Cell L 6 (w-z) := by
  have hw' := mid_cell cell hw
  have hz' := diff_cell cell hz
  constructor <;> intro l hl
  · rw [inner_add_left]
    linarith only [hw' l hl,hz' l hl]
  · have hn := hz' (-l) (L.neg_mem hl)
    rw [inner_neg_right,norm_neg] at hn
    rw [inner_sub_left]
    linarith only [hw' l hl,hn]

variable {V : Finset E} {D a : ℝ} {x v : E}

omit [DecidableEq E] in
theorem translate_lower (e : Endpoints L U V D a) (tr : ∀ p ∈ U, p - u ∈ L)
    (hne : U.Nonempty) (hx : x - u ∈ L) (hv : v ∈ V) (l : E) (hl : l ∈ L) :
    D ≤ ‖x + v + l‖ ^ 2 ∧ D ≤ ‖x - v + l‖ ^ 2 := by
  obtain ⟨p,hp⟩ := hne
  have hxp : x - p ∈ L := by
    simpa only [sub_sub_sub_cancel_right] using L.sub_mem hx (tr p hp)
  have low := e.lower p hp v hv _ (L.add_mem hxp hl)
  rwa [show p + v + (x-p+l) = x+v+l by abel, show p - v + (x-p+l) = x-v+l by abel] at low

private theorem endpoint_lower (e : Endpoints L U V D a) (tr : ∀ p ∈ U, p - u ∈ L)
    (hw : w ∈ W L U i) (hz : z ∈ Z L U i) (hv : v ∈ V) :
    D ≤ ‖w+z‖^2 + ‖v‖^2 ∧ D ≤ ‖w-z‖^2 + ‖v‖^2 := by
  obtain ⟨p,hp,_⟩ := mem_W.mp hw
  have each (t : E) (ht : t-u ∈ L) : D ≤ ‖t‖^2 + ‖v‖^2 := by
    obtain ⟨h₁,h₂⟩ := translate_lower e tr ⟨p,hp⟩ ht hv 0 L.zero_mem
    rw [add_zero] at h₁ h₂
    linarith only [h₁,h₂,parallelogram_law_with_norm ℝ t v]
  obtain ⟨ha,hb⟩ := legal tr hw hz
  exact ⟨each _ ha,each _ hb⟩

/-- The bounds hold pointwise for every second-list entry. Averaging the
two signs of the unused recombination cancels the lower reference cost
without choosing a minimizer of the first translate. -/
theorem energy (e : Endpoints L U V D a) (tr : ∀ p ∈ U, p - u ∈ L)
    (hw : w ∈ W L U i) (hz : z ∈ Z L U i) (hv : v ∈ V) :
    ‖w+z‖^2 + ‖v‖^2 ≤ D + 4*a ∧ ‖w-z‖^2 + ‖v‖^2 ≤ D + 4*a := by
  obtain ⟨z',hz',hz₁,hz₂⟩ := partner_W hw
  obtain ⟨w',hw',hw₁,hw₂⟩ := partner_Z hz
  have first : ‖w‖^2 + ‖z'‖^2 + ‖v‖^2 ≤ D+a := by
    linarith only [e.upper _ hz₁ v hv,e.upper _ hz₂ v hv,parallelogram_law_with_norm ℝ w z']
  have second : ‖w'‖^2 + ‖z‖^2 + ‖v‖^2 ≤ D+a := by
    linarith only [e.upper _ hw₁ v hv,e.upper _ hw₂ v hv,parallelogram_law_with_norm ℝ w' z]
  obtain ⟨u₁,u₂⟩ := endpoint_lower e tr hw' hz' hv
  have lower : D ≤ ‖w'‖^2 + ‖z'‖^2 + ‖v‖^2 := by
    linarith only [u₁,u₂,parallelogram_law_with_norm ℝ w' z']
  obtain ⟨d₁,d₂⟩ := endpoint_lower e tr hw hz hv
  constructor <;>
    linarith only [first,second,lower,d₁,d₂,parallelogram_law_with_norm ℝ w z]

/-- Counting group members before deduplication counts every ordered
pair exactly once. -/
theorem group_count (L : AddSubgroup E) (U : Finset E) :
    ∑ i ∈ labels L U, #(group L U i) = #U ^ 2 := by
  have di : (labels L U : Set (E ⧸ L)).PairwiseDisjoint (group L U) := by
    intro i _ j _ nij
    refine disjoint_left.mpr ?_
    rintro ⟨p,q⟩ hi hj
    exact nij ((mem_group.mp hi).2.2.symm.trans (mem_group.mp hj).2.2)
  have eq : (labels L U).biUnion (group L U) = U ×ˢ U := by
    ext ⟨p,q⟩
    rw [mem_biUnion,mem_product]
    constructor
    · rintro ⟨i,_,h⟩
      exact ⟨(mem_group.mp h).1,(mem_group.mp h).2.1⟩
    · rintro ⟨hp,hq⟩
      exact ⟨_,mem_labels hp hq,mem_group.mpr ⟨hp,hq,rfl⟩⟩
  rw [← card_biUnion di,eq,card_product,sq]

theorem W_count (tr : ∀ x ∈ U, x - u ∈ L) :
    ∑ i ∈ labels L U, #(W L U i) = #(U+U) := by
  have di : (labels L U : Set (E ⧸ L)).PairwiseDisjoint (W L U) := by
    intro i _ j _ nij
    exact disjoint_left.mpr fun _ hi hj => nij ((W_tag tr hi).symm.trans (W_tag tr hj))
  have eq : (labels L U).biUnion (W L U) = (U+U).image ((1/2:ℝ) • ·) := by
    ext y
    rw [mem_biUnion,mem_image]
    constructor
    · rintro ⟨i,_,hw⟩
      obtain ⟨p,hp,q,hq,_,rfl⟩ := mem_W.mp hw
      exact ⟨p+q, add_mem_add hp hq, rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hy
      exact ⟨_,mem_labels hp hq,(pieces hp hq rfl).1⟩
  rw [← card_biUnion di,eq,card_image_of_injective _ (smul_right_injective E
    (by norm_num : (1/2:ℝ) ≠ 0))]

theorem Z_count (L : AddSubgroup E) (U : Finset E) :
    ∑ i ∈ labels L U, #(Z L U i) = #(U-U) := by
  have di : (labels L U : Set (E ⧸ L)).PairwiseDisjoint (Z L U) := by
    intro i _ j _ nij
    exact disjoint_left.mpr fun _ hi hj => nij ((Z_tag hi).symm.trans (Z_tag hj))
  have eq : (labels L U).biUnion (Z L U) = (U-U).image ((1/2:ℝ) • ·) := by
    ext y
    rw [mem_biUnion,mem_image]
    constructor
    · rintro ⟨i,_,hz⟩
      obtain ⟨p,hp,q,hq,_,rfl⟩ := mem_Z.mp hz
      exact ⟨p-q, sub_mem_sub hp hq, rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hy
      exact ⟨_,mem_labels hp hq,(pieces hp hq rfl).2⟩
  rw [← card_biUnion di,eq,card_image_of_injective _ (smul_right_injective E
    (by norm_num : (1/2:ℝ) ≠ 0))]

/-- The side lengths charge the two signed sumsets exactly once. -/
theorem perimeter_eq (tr : ∀ x ∈ U, x - u ∈ L) :
    (∑ i ∈ labels L U, (#(W L U i) + #(Z L U i))) = #(U+U) + #(U-U) := by
  rw [sum_add_distrib,W_count tr,Z_count]

theorem labels_bound (tr : ∀ x ∈ U, x - u ∈ L) :
    2 * #(labels L U) ≤ #(U+U) + #(U-U) := by
  rw [← perimeter_eq tr,Nat.mul_comm]
  calc
    _ = ∑ _i ∈ labels L U, 2 := by simp
    _ ≤ _ := sum_le_sum fun _ hi => Nat.add_le_add (nonempty hi).1.card_pos
      (nonempty hi).2.card_pos

end CVP.Recombination
