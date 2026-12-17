import ExactCVP.ReleasePivotEmbed

/-!
# The unprojected suffix of a longer basis map
-/

noncomputable section

namespace CVPRelease.Pivot

open CVP.FlagBasis GS Pick ChartBasis InnerProductSpace

variable {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Include a suffix by padding with zeros on the left. -/
def pad (n j : ℕ) : (Fin (n-j) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := if h : j ≤ i.val then x ⟨i.val-j, Nat.sub_lt_sub_right h i.isLt⟩ else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

theorem pad_before (x : Fin (n-j) → ℝ) (k : Fin n) (hk : k.val < j) :
    pad n j x k = 0 := dite_eq_right (Nat.not_le.mpr hk)

theorem pad_offset (x : Fin (n-j) → ℝ) (i : Fin (n-j)) :
    pad n j x (offset j i) = x i := by
  simp [pad, offset]

variable (B : (Fin n → ℝ) →ₗ[ℝ] E)

/-- Restrict the domain to the actual suffix before taking any projection. -/
def rawSuffix (j : ℕ) : (Fin (n-j) → ℝ) →ₗ[ℝ] E := B.comp (pad n j)

theorem column_rawSuffix (i : Fin (n-j)) :
    column (rawSuffix B j) i = column B (offset j i) := by
  rw [column, rawSuffix, LinearMap.comp_apply, column]
  apply congrArg B
  funext k
  rcases lt_or_ge k.val j with hk | hk
  · have ne : k ≠ offset j i := by
      intro e
      have : k.val = j + i.val := congrArg Fin.val e
      omega
    rw [pad_before _ _ hk, Pi.single_eq_of_ne ne]
  · let b : Fin (n-j) := ⟨k.val-j, Nat.sub_lt_sub_right hk k.isLt⟩
    have eq : k = offset j b := Fin.ext (Nat.add_sub_of_le hk).symm
    rw [eq, pad_offset]
    simp [Pi.single_apply, Fin.ext_iff,offset]

variable (A : Matrix (Fin (n-j)) (Fin (n-j)) ℤ)

theorem column_embed_before (i : Fin n) (hi : i.val < j) :
    column (transform B (embed n j A)) i = column B i := by
  have h : (embed n j A).col i = (1 : Matrix (Fin n) (Fin n) ℤ).col i :=
    funext fun k => embed_prefix A k i hi
  rw [← GS.evalInt_col, h, GS.evalInt_col, transform_one]

theorem rawSuffix_embed :
    rawSuffix (transform B (embed n j A)) j = transform (rawSuffix B j) A := by
  apply (Pi.basisFun ℝ (Fin (n-j))).ext
  intro i
  rw [Pi.basisFun_apply]
  change column _ i = column _ i
  rw [column_rawSuffix, ← GS.evalInt_col, ← GS.evalInt_col]
  change B (fun k => (embed n j A k (offset j i) : ℝ)) =
    B (pad n j (fun k => (A k i : ℝ)))
  apply congrArg B
  funext k
  rcases lt_or_ge k.val j with hk | hk
  · rw [embed_suffix, concat_of_lt _ _ _ hk, Int.cast_zero, pad_before _ _ hk]
  · let b : Fin (n-j) := ⟨k.val-j, Nat.sub_lt_sub_right hk k.isLt⟩
    have eq : k = offset j b := Fin.ext (Nat.add_sub_of_le hk).symm
    rw [eq,embed_offset,pad_offset]

variable (S : Submodule ℝ E)

theorem span_embed_before {k : ℕ} (hk : k ≤ j) :
    prefixSpan S (column (transform B (embed n j A))) k = prefixSpan S (column B) k := by
  unfold prefixSpan
  rw [Set.image_congr (show Set.EqOn (column (transform B (embed n j A))) (column B)
    {i | i.val < k} from fun i hi => column_embed_before B A i (lt_of_lt_of_le hi hk))]

theorem span_rawSuffix (j k : ℕ) :
    prefixSpan (prefixSpan S (column B) j) (column (rawSuffix B j)) k =
      prefixSpan S (column B) (j+k) := by
  apply le_antisymm
  · refine prefixSpan_le _ _ (prefixSpan_mono _ _ (Nat.le_add_right _ _)) fun i hi => ?_
    rw [column_rawSuffix]
    exact mem_prefixSpan _ _ (i := offset j i) (Nat.add_lt_add_left hi j)
  · refine prefixSpan_le _ _ ((le_prefixSpan _ _ _).trans (le_prefixSpan _ _ _)) fun i hi => ?_
    rcases lt_or_ge i.val j with h | h
    · exact le_prefixSpan _ _ _ (mem_prefixSpan _ _ h)
    · let b : Fin (n-j) := ⟨i.val-j, Nat.sub_lt_sub_right h i.isLt⟩
      have eq : i = offset j b := Fin.ext (Nat.add_sub_of_le h).symm
      rw [eq, ← column_rawSuffix]
      exact mem_prefixSpan _ _ (i := b) (by dsimp [b]; omega)

variable [FiniteDimensional ℝ E]

theorem gs_rawSuffix (i : Fin (n-j)) :
    gs (prefixSpan S (column B) j) (column (rawSuffix B j)) i =
      gs S (column B) (offset j i) := by
  simp only [gs,span_rawSuffix,column_rawSuffix]
  rfl

theorem gs_embed_before (i : Fin n) (hi : i.val < j) :
    gs S (column (transform B (embed n j A))) i = gs S (column B) i := by
  simp only [gs,span_embed_before B A S hi.le,column_embed_before B A i hi]

theorem gs_embed_offset (i : Fin (n-j)) :
    gs S (column (transform B (embed n j A))) (offset j i) =
      gs (prefixSpan S (column B) j) (column (transform (rawSuffix B j) A)) i := by
  rw [← gs_rawSuffix, span_embed_before B A S le_rfl, rawSuffix_embed]

/-- The projection in the short-vector test agrees with the existing
projected suffix map on all real coefficients. -/
theorem project_rawSuffix (j : ℕ) (x : Fin (n-j) → ℝ) :
    (flag B j)ᗮ.starProjection (rawSuffix B j x) = Pick.suffix B j x := by
  have eq : (flag B j)ᗮ.starProjection.toLinearMap.comp (rawSuffix B j) = Pick.suffix B j := by
    apply (Pi.basisFun ℝ (Fin (n-j))).ext
    intro i
    rw [Pi.basisFun_apply]
    change (flag B j)ᗮ.starProjection (column (rawSuffix B j) i) = column (Pick.suffix B j) i
    rw [column_rawSuffix, column_suffix]
  exact LinearMap.congr_fun eq x

#print axioms column_rawSuffix
#print axioms rawSuffix_embed
#print axioms gs_embed_before
#print axioms gs_embed_offset
#print axioms project_rawSuffix

end CVPRelease.Pivot
