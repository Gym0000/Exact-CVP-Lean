import ExactCVP.ReleaseTileRowsBuckets

/-!
# Correctness of selection by one integer hash draw

The coordinate equivalence is proof data. In the original basis the
executable join consumes the source coefficients directly. In any other
coordinate system its finite change of basis can be supplied as integer
columns. Both cases give the same interface to the counting lemmas.
-/

namespace CVPRelease.TileRows

open Spec Twice CVP.FixedMoves CVP.ListCard CVP.BinaryFiber Finset
open CVP.Recombination (Draw classOf selected tagCode_class mem_labels)

variable {m n k : ℕ} (B : Basis m n)

/-- Map original coefficients into the subgroup of the given matrix. -/
noncomputable def embed : Coeff n →+ groupOf B where
  toFun a := ⟨point B a, ⟨a,rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    have zero := point_sub B 0 0
    rw [sub_zero, sub_self] at zero
    exact zero
  map_add' a b := Subtype.ext (point_add B a b)

theorem embed_bijective (ind : LinearIndependent ℚ B.col) : Function.Bijective (embed B) := by
  constructor
  · intro a b e
    apply residual_injective B 0 ind
    have eq : point B a = point B b := congrArg Subtype.val e
    rw [CVP.FixedMoves.residual, CVP.FixedMoves.residual, eq]
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (show x ∈ lattice B from hx)
    exact ⟨a,rfl⟩

/-- The inverse of the embedding into the original lattice. -/
noncomputable def coordinates (ind : LinearIndependent ℚ B.col) : groupOf B ≃+ Coeff n :=
  (AddEquiv.ofBijective (embed B) (embed_bijective B ind)).symm

theorem coordinates_embed (ind : LinearIndependent ℚ B.col) (a : Coeff n) :
    coordinates B ind (embed B a) = a :=
  (AddEquiv.ofBijective (embed B) (embed_bijective B ind)).symm_apply_apply a

/-- Neither the target nor the half-shift affects the geometric tag. -/
theorem groupTag_class (s : Fin m → ℚ) (h a b : Coeff n) :
    groupTag B s h a b = classOf (groupOf B) (embed B (a - b)) :=
  congrArg (QuotientAddGroup.mk' (groupOf B)) (Z_eq B s h a b)

variable {B} {a b : Coeff n} {xs : List (Coeff n)}
  (coord : groupOf B ≃+ Coeff n) (φ : Draw k n)

open scoped Classical in
/-- The affine equality for each ordered source pair uses exactly the
matrix and offset of the draw that selects its geometric group. -/
theorem groupTag_selected_iff (s : Fin m → ℚ) (h : Coeff n) (ha : a ∈ xs) (hb : b ∈ xs) :
    groupTag B s h a b ∈ selected (groupOf B) coord (residuals B (shifted B s h) xs) φ ↔
      φ.1.mulVec (fun j => (coord (embed B a) j : Bit)) =
        φ.1.mulVec (fun j => (coord (embed B b) j : Bit)) + φ.2 := by
  have hx := (mem_shifted B s h).mpr ⟨a,ha,rfl⟩
  have hy := (mem_shifted B s h).mpr ⟨b,hb,rfl⟩
  have occupied : groupTag B s h a b ∈
      CVP.Recombination.labels (groupOf B) (residuals B (shifted B s h) xs) := mem_labels hx hy
  rw [selected, mem_filter, and_iff_right occupied, groupTag_class,
    tagCode_class, map_sub, map_sub, Matrix.mulVec_sub, sub_eq_iff_eq_add']
  rfl

/-- It suffices to know the coordinate conversion on the source list. -/
theorem hashPairsWith_matched (s : Fin m → ℚ) (h : Coeff n) (nd : xs.Nodup)
    (code : Coeff n → Coeff n) (agree : ∀ a ∈ xs, code a = coord (embed B a)) :
    Matched B s h xs coord φ (hashPairsWith code φ xs) := by
  refine ⟨hashPairsWith_nodup code φ nd, fun a b => ?_⟩
  rw [mem_hashPairsWith]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  rw [agree a ha, agree b hb, groupTag_selected_iff coord φ s h ha hb]

/-- No coordinate conversion is needed for the canonical input basis. -/
theorem hashPairs_matched (s : Fin m → ℚ) (h : Coeff n) (ind : LinearIndependent ℚ B.col)
    (nd : xs.Nodup) : Matched B s h xs (coordinates B ind) φ (hashPairs φ xs) :=
  hashPairsWith_matched (coordinates B ind) φ s h nd id
    (fun a _ => (coordinates_embed B ind a).symm)

/-- Integer matrix-vector multiplication with the images of the basis
vectors supplied as columns. -/
def recode (columns : Fin n → Coeff n) (a : Coeff n) : Coeff n := fun j =>
  (List.ofFn fun i => a i * columns i j).foldr (· + ·) 0

/-- The finite table specifying the conversion for an arbitrary coordinate
equivalence. Its construction from geometric data is only used in proofs. -/
noncomputable def basisColumns (i : Fin n) : Coeff n :=
  coord (embed B (fun j => if i = j then 1 else 0))

theorem recode_basisColumns (a : Coeff n) :
    recode (basisColumns coord) a = coord (embed B a) := by
  conv_rhs => rw [pi_eq_sum_univ a, map_sum, map_sum]
  funext j
  simp only [recode, ← List.sum_eq_foldr, List.sum_ofFn, Finset.sum_apply, map_zsmul]
  simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, basisColumns]

/-- A conversion table, when needed, is independent of the draw, target
and source list. The only table hypothesis concerns its n columns. -/
theorem hashPairs_columns_matched (s : Fin m → ℚ) (h : Coeff n) (nd : xs.Nodup)
    {columns : Fin n → Coeff n} (cols : columns = basisColumns coord) :
    Matched B s h xs coord φ (hashPairsWith (recode columns) φ xs) :=
  hashPairsWith_matched coord φ s h nd _ (fun a _ => cols ▸ recode_basisColumns coord a)

/-- The concrete key list is duplicate-free and maps bijectively onto
the selected quotient labels, including when both sets are empty. -/
theorem hash_chosen_bijOn (s : Fin m → ℚ) (h : Coeff n) (ind : LinearIndependent ℚ B.col)
    (nd : xs.Nodup) :
    (chosen (hashPairs φ xs)).Nodup ∧
    Set.BijOn (keyTag B s h) (↑(chosen (hashPairs φ xs)).toFinset)
      (↑(selected (groupOf B) (coordinates B ind) (residuals B (shifted B s h) xs) φ)) :=
  ⟨chosen_nodup _, (hashPairs_matched φ s h ind nd).chosen_bijOn ind⟩

#print axioms embed
#print axioms embed_bijective
#print axioms coordinates
#print axioms coordinates_embed
#print axioms groupTag_class
#print axioms groupTag_selected_iff
#print axioms hashPairsWith_matched
#print axioms hashPairs_matched
#print axioms recode
#print axioms basisColumns
#print axioms recode_basisColumns
#print axioms hashPairs_columns_matched
#print axioms hash_chosen_bijOn

end CVPRelease.TileRows
