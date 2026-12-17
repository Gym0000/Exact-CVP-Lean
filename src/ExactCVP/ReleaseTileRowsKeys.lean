import ExactCVP.ReleaseTileRowsCard

/-!
# Integer keys of the matched ordered pairs

A draw can select many pairs with the same digit vector. The list of keys
drops those repetitions, while the raw list keeps every ordered pair.
The geometric quotient is used only to specify and prove the correspondence.
-/

namespace CVPRelease.TileRows

open Spec Twice CVP.FixedMoves CVP.ListCard Finset
open CVP.Recombination (Draw selected group)

variable {m n k : ℕ}

/-- The integer key of a raw record. -/
def key (p : Pair n) : Coeff n := label p.1 p.2

/-- Enumerate occupied keys from the stream, without enumerating the
coefficient square or all possible digit vectors. -/
def chosen (raw : List (Pair n)) : List (Coeff n) :=
  (keepRows key raw).map key

theorem chosen_nodup (raw : List (Pair n)) : (chosen raw).Nodup :=
  keepRows_unique key raw

theorem mem_chosen {raw : List (Pair n)} {d : Coeff n} :
    d ∈ chosen raw ↔ ∃ a b, (a,b) ∈ raw ∧ label a b = d := by
  rw [chosen, map_keepRows, List.mem_dedup, List.mem_map]
  exact ⟨fun ⟨⟨a,b⟩, hp, e⟩ => ⟨a,b,hp,e⟩, fun ⟨a,b,hp,e⟩ => ⟨(a,b),hp,e⟩⟩

theorem label_normal (a b : Coeff n) : label (label a b) 0 = label a b := by
  funext j
  simp only [label, Pi.zero_apply, sub_zero, Int.emod_emod]

theorem chosen_normal {raw : List (Pair n)} {d : Coeff n} (hd : d ∈ chosen raw) :
    label d 0 = d := by
  obtain ⟨a,b,_,rfl⟩ := mem_chosen.mp hd
  exact label_normal a b

/-- No double charging and no missing records when splitting the stream
by its occupied keys. -/
theorem sum_fiber_lengths {raw : List (Pair n)} (nd : raw.Nodup) :
    ((chosen raw).map fun d => (selectPairs raw d).length).sum = raw.length := by
  have maps : Set.MapsTo (key (n := n)) (↑raw.toFinset) (↑(chosen raw).toFinset) := by
    rintro ⟨a,b⟩ hp
    exact List.mem_toFinset.mpr (mem_chosen.mpr ⟨a,b,List.mem_toFinset.mp hp,rfl⟩)
  rw [← List.sum_toFinset _ (chosen_nodup raw), ← List.toFinset_card_of_nodup nd,
    Finset.card_eq_sum_card_fiberwise maps]
  refine Finset.sum_congr rfl fun d _ => ?_
  have eq : (selectPairs raw d).toFinset = raw.toFinset.filter (fun p => key p = d) := by
    ext p
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, mem_selectPairs]
    rfl
  rw [← eq]
  exact (List.toFinset_card_of_nodup (show (selectPairs raw d).Nodup from nd.filter _)).symm

variable (B : Basis m n) (s : Fin m → ℚ) (h : Coeff n)

/-- Read a normalized digit vector as a quotient label. The auxiliary
seed need not be a record of the source list. -/
noncomputable def keyTag (d : Coeff n) := groupTag B s h d 0

theorem keyTag_label (a b : Coeff n) :
    keyTag B s h (label a b) = groupTag B s h a b :=
  tag_eq_of_label B s h (label_normal a b)

theorem keyTag_injOn (ind : LinearIndependent ℚ B.col) (raw : List (Pair n)) :
    Set.InjOn (keyTag B s h) (↑(chosen raw).toFinset) := by
  intro d hd e he eq
  have same : label d 0 = label e 0 := (tag_eq_iff_label B s h ind).mp eq
  rwa [chosen_normal (List.mem_toFinset.mp hd), chosen_normal (List.mem_toFinset.mp he)] at same

/-- Every matching ordered occurrence is present, exactly once, for
this one matrix and offset. With distinct input coefficients each value
pair specifies a unique pair of source positions. -/
structure Matched (xs : List (Coeff n)) (coord : groupOf B ≃+ Coeff n)
    (φ : Draw k n) (raw : List (Pair n)) : Prop where
  nodup : raw.Nodup
  mem : ∀ a b, (a,b) ∈ raw ↔ a ∈ xs ∧ b ∈ xs ∧
    groupTag B s h a b ∈ selected (groupOf B) coord (residuals B (shifted B s h) xs) φ

variable {B s h} {xs : List (Coeff n)} {coord : groupOf B ≃+ Coeff n}
  {φ : Draw k n} {raw : List (Pair n)} {d : Coeff n}

namespace Matched

theorem selected_of_mem (ok : Matched B s h xs coord φ raw) (hd : d ∈ chosen raw) :
    keyTag B s h d ∈ selected (groupOf B) coord (residuals B (shifted B s h) xs) φ := by
  obtain ⟨a,b,hp,rfl⟩ := mem_chosen.mp hd
  rw [keyTag_label]
  exact ((ok.mem a b).mp hp).2.2

open scoped Classical in
/-- Completeness uses occupancy of the selected label, not a bound on
the size of its group. -/
theorem chosen_bijOn (ok : Matched B s h xs coord φ raw) (ind : LinearIndependent ℚ B.col) :
    Set.BijOn (keyTag B s h) (↑(chosen raw).toFinset)
      (↑(selected (groupOf B) coord (residuals B (shifted B s h) xs) φ)) := by
  refine ⟨fun _ hd => ok.selected_of_mem (List.mem_toFinset.mp hd),
    keyTag_injOn B s h ind raw, ?_⟩
  intro i hi
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨a,ha,rfl⟩ := (mem_shifted B s h).mp hx
  obtain ⟨b,hb,rfl⟩ := (mem_shifted B s h).mp hy
  have hp := (ok.mem a b).mpr ⟨ha,hb,hi⟩
  exact ⟨label a b, List.mem_toFinset.mpr (mem_chosen.mpr ⟨a,b,hp,rfl⟩), keyTag_label B s h a b⟩

/-- A selected key brings along its entire reference fiber. The matching
test is constant over all pairs with the same digits. -/
theorem mem_fiber (ok : Matched B s h xs coord φ raw) (hd : d ∈ chosen raw)
    (p : Pair n) : p ∈ selectPairs raw d ↔ p ∈ pairs xs d := by
  obtain ⟨a,b⟩ := p
  rw [mem_selectPairs, mem_pairs, ok.mem]
  constructor
  · rintro ⟨⟨ha,hb,_⟩,e⟩
    exact ⟨ha,hb,e⟩
  · rintro ⟨ha,hb,e⟩
    have hi := ok.selected_of_mem hd
    rw [← e, keyTag_label] at hi
    exact ⟨⟨ha,hb,hi⟩,e⟩

theorem fiber_perm (ok : Matched B s h xs coord φ raw) (nd : xs.Nodup)
    (hd : d ∈ chosen raw) : (selectPairs raw d).Perm (pairs xs d) :=
  (List.perm_ext_iff_of_nodup (ok.nodup.filter _) (pairs_nodup nd d)).mpr (ok.mem_fiber hd)

/-- Transport any additive count over the concrete key list. -/
theorem sum_chosen (ok : Matched B s h xs coord φ raw) (ind : LinearIndependent ℚ B.col)
    (f : Coeff n → ℕ) (g : Ambient m ⧸ groupOf B → ℕ)
    (each : ∀ d ∈ chosen raw, f d = g (keyTag B s h d)) :
    ((chosen raw).map f).sum =
      ∑ i ∈ selected (groupOf B) coord (residuals B (shifted B s h) xs) φ, g i := by
  rw [← List.sum_toFinset _ (chosen_nodup raw)]
  obtain ⟨maps,inj,surj⟩ := ok.chosen_bijOn ind
  exact Finset.sum_nbij (keyTag B s h) (fun _ hd => maps hd) inj surj
    (fun _ hd => each _ (List.mem_toFinset.mp hd))

open scoped Classical in
/-- All three cardinalities for an actual bucket output in any order. -/
theorem fiber_counts {t t₂ : Fin m → ℚ} (ok : Matched B s h xs coord φ raw)
    (place : Placement t s t₂) (ind : LinearIndependent ℚ B.col)
    (nd : xs.Nodup) (hd : d ∈ chosen raw) :
    let U := residuals B (shifted B s h) xs
    let C := prepare B t s t₂
    let i := keyTag B s h d
    let ps := selectPairs raw d
    (CVP.Recombination.W (groupOf B) U i).card = (keepRows (C.midRow h) ps).length ∧
    (CVP.Recombination.Z (groupOf B) U i).card = (keepRows C.diffRow ps).length ∧
    (group (groupOf B) U i).card = ps.length := by
  have counts := row_counts B h place ind nd d 0
  dsimp only at counts ⊢
  rw [chosen_normal hd] at counts
  exact ⟨counts.1.trans (kept_length_eq _ (ok.mem_fiber hd)).symm,
    counts.2.1.trans (kept_length_eq _ (ok.mem_fiber hd)).symm,
    counts.2.2.trans (ok.fiber_perm nd hd).length_eq.symm⟩

end Matched

#print axioms key
#print axioms chosen
#print axioms chosen_nodup
#print axioms mem_chosen
#print axioms label_normal
#print axioms chosen_normal
#print axioms sum_fiber_lengths
#print axioms keyTag
#print axioms keyTag_label
#print axioms keyTag_injOn
#print axioms Matched
#print axioms Matched.selected_of_mem
#print axioms Matched.chosen_bijOn
#print axioms Matched.mem_fiber
#print axioms Matched.fiber_perm
#print axioms Matched.sum_chosen
#print axioms Matched.fiber_counts

end CVPRelease.TileRows
