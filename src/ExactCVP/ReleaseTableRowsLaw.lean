import ExactCVP.ReleaseTableRowsKeys

/-!
# Exact finite law and support

Decoding, the real score and the PMFs belong to the specification. The
pointwise equality is proved first, so the result also applies to arbitrary
observations with missed optima, coincidences, ties or no observations.
-/

namespace CVPRelease.TableRows

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.FixedMoves CVP.ListCard GDD.Prob
open Front (Bits)

variable {p m B N : ℕ}

section Decoding

variable {G : Type*} [AddCommGroup G] (b : G ≃+ Vec m)

/-- Proof-only finite-set view. Take the image under the inverse coordinates,
forgetting order. The machine-facing result remains the ordered list. -/
noncomputable def decoded (xs : List (Vec m)) : Finset G :=
  xs.toFinset.map b.symm.toEquiv.toEmbedding

theorem mem_decoded (xs : List (Vec m)) (v : G) :
    v ∈ decoded b xs ↔ b v ∈ xs := by
  rw [decoded, Finset.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change b (b.symm z) ∈ xs
    rwa [AddEquiv.apply_symm_apply, ← List.mem_toFinset]
  · exact fun hv => ⟨b v, List.mem_toFinset.mpr hv, b.symm_apply_apply v⟩

theorem mem_map_symm (xs : List (Vec m)) (v : G) :
    v ∈ xs.map b.symm ↔ b v ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [AddEquiv.apply_symm_apply]
  · exact fun hv => ⟨b v, hv, b.symm_apply_apply v⟩

theorem card_decoded {xs : List (Vec m)} (h : xs.Nodup) :
    (decoded b xs).card = xs.length := by
  rw [decoded, Finset.card_map, List.toFinset_card_of_nodup h]

@[simp] theorem decoded_nil : decoded b [] = ∅ := by
  ext v
  simp [mem_decoded]

end Decoding

section Transfer

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec m) (order : Order m) (t : E) {q : ℝ} {qSq : ℚ}
    (hsq : (qSq : ℝ) = q ^ 2) (n₀ : ℕ) (s : Vec m → ℚ)
    (hs : ∀ z, (s z : ℝ) = Cover.score K t (b.symm z))

include hsq hs

/-- A generic exact score suffices, without a closest point or a bound on the
sampler. The list of observations need only decode to the specified history. -/
theorem decoded_select_eq_table (w : ℕ) (xs : List (Vec m))
    (h : List (Cover.Batch N m))
    (hobs : xs.map b.symm = Cover.collect (Cover.one e M b order w) h) :
    decoded b (select s (margin n₀ qSq) xs) = Cover.table e M b order t q n₀ w h := by
  have compare (v u : K) :
      s (b v) ≤ s (b u) + margin n₀ qSq ↔
        Cover.score K t v ≤ Cover.score K t u + (n₀ : ℝ)^3 * q^2 := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_add, hs, hs, margin_cast hsq,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  ext v
  rw [mem_decoded, mem_select_iff, Cover.mem_table_iff, ← hobs, mem_map_symm]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun hle u hu => (compare v u).mp (hle _ ((mem_map_symm b xs u).mp hu))
  · intro hle z hz
    have hc := (compare v (b.symm z)).mpr (hle _ (List.mem_map_of_mem hz))
    rwa [AddEquiv.apply_symm_apply] at hc

/-- Pushforward through the whole table constructor using a supplied exact
coefficient score. The feature equivalence is arbitrary. No history is rejected. -/
theorem law_of_score (j w R : ℕ) (sample : Bits B → Vec m) :
    (Poisson.uniform (Tape m j w B R)).map
      (fun x => decoded b (select s (margin n₀ qSq) (raw order j w R sample x))) =
      Cover.tableLaw e M b order t q n₀ (Front.groups j) j w sample R := by
  rw [Cover.tableLaw, ← batches_law, PMF.map_comp]
  apply congrArg (fun f => (Poisson.uniform (Tape m j w B R)).map f)
  funext x
  exact decoded_select_eq_table e M b order t hsq n₀ s hs w _ _
    (raw_map_any e M b order j w R sample x)

end Transfer

section Matrix

variable {A : Matrix (Fin p) (Fin m) ℚ} (hA : LinearIndependent ℚ A.col)
    (t : Fin p → ℚ) {qSq : ℚ} {q : ℝ} (hsq : (qSq : ℝ) = q ^ 2)
    (n₀ : ℕ) (order : Order m) (M : Maps (15 * 0) m)
    (j w R : ℕ) (sample : Bits B → Vec m)

include hsq

/-- Matrix law with an arbitrary feature equivalence and any coefficient
equivalence whose inverse represents the columns of A. Full column rank
supplies such a decoder in `rows_law` below. -/
theorem rows_law_coords (e : groupOf A ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ))
    (b : groupOf A ≃+ Vec m) (hb : ∀ z, (b.symm z : Ambient p) = point A z) :
    (Poisson.uniform (Tape m j w B R)).map
        (fun x => decoded b (rows A t qSq n₀ order j w R sample x)) =
      Cover.tableLaw e M b order (Front.target t) q n₀ (Front.groups j) j w sample R :=
  law_of_score e M b order _ hsq n₀ (score A t) (score_cast A t b hb) j w R sample

/-- Deterministic agreement for every single tape, before taking probabilities. -/
theorem decoded_rows_eq_table (x : Tape m j w B R) :
    decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x) =
      Cover.table (Front.layout hA order) M (Front.coordinates hA) order
        (Front.target t) q n₀ w (batches j w R sample x) :=
  decoded_select_eq_table _ M _ order _ hsq n₀ (score A t)
    (score_cast A t _ (Front.coordinates_point hA)) w _ _
    (raw_map _ M _ order (Front.layout_split hA order) j w R sample x)

/-- Equality of the complete unconditioned PMFs for an arbitrary finite-bit
sampler and any repetition count, with no precision or width hypotheses. -/
theorem rows_law :
    (Poisson.uniform (Tape m j w B R)).map
        (fun x => decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x)) =
      Cover.tableLaw (Front.layout hA order) M (Front.coordinates hA) order
        (Front.target t) q n₀ (Front.groups j) j w sample R :=
  rows_law_coords t hsq n₀ order M j w R sample _ _ (Front.coordinates_point hA)

/-- The same law at any supplied representation of the group count. -/
theorem rows_law_groups [NeZero N] (hN : N = 4 ^ (j + 1)) :
    (Poisson.uniform (Tape m j w B R)).map
        (fun x => decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x)) =
      Cover.tableLaw (Front.layout hA order) M (Front.coordinates hA) order
        (Front.target t) q n₀ N j w sample R := by
  have he : N = Front.groups j := hN.trans (Front.groups_eq j).symm
  subst he
  exact rows_law hA t hsq n₀ order M j w R sample

/-- In particular, an atom of the target law occurs precisely when realized
by some finite input string. This statement includes the empty atom. -/
theorem mem_support_iff (T : Finset (groupOf A)) :
    T ∈ (Cover.tableLaw (Front.layout hA order) M (Front.coordinates hA) order
      (Front.target t) q n₀ (Front.groups j) j w sample R).support ↔
      ∃ x : Tape m j w B R,
        decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x) = T := by
  rw [← rows_law hA t hsq, PMF.mem_support_map_iff]
  exact ⟨fun ⟨x, _, he⟩ => ⟨x, he⟩, fun ⟨x, he⟩ => ⟨x, uniform_mem x, he⟩⟩

omit hsq in
/-- The support is finite even though the ambient lattice may be infinite. -/
theorem support_finite (q : ℝ) :
    (Cover.tableLaw (Front.layout hA order) M (Front.coordinates hA) order
      (Front.target t) q n₀ (Front.groups j) j w sample R).support.Finite := by
  rw [Cover.tableLaw, ← batches_law, PMF.map_comp, PMF.support_map]
  exact (Set.toFinite _).image _

/-- Simultaneous coverage of the *raw* roots is exactly the success event.
This equivalence holds pointwise, including for zero tolerance. -/
theorem rows_correct_iff (x : Tape m j w B R) :
    decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x) =
        Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ) ^ 3) ↔
      ∀ v ∈ Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ) ^ 3),
        Front.coordinates hA v ∈ raw order j w R sample x := by
  let key : Maps (15 * 0) m := fun i => Fin.elim0 i
  rw [decoded_rows_eq_table hA t hsq n₀ order key, Cover.table_eq_iff,
    ← raw_map _ _ _ order (Front.layout_split hA order)]
  simp only [Cover.Covers, mem_map_symm]

omit hsq in
/-- Use the positive square root only on the proof side. -/
theorem build_law (hqSq : 0 < qSq) :
    (Poisson.uniform (Tape m j w B R)).map
        (fun x => decoded (Front.coordinates hA) (build A t qSq n₀ j w R sample x)) =
      Cover.tableLaw (Front.layout hA (standardOrder m)) M (Front.coordinates hA)
        (standardOrder m) (Front.target t) (Real.sqrt (qSq : ℝ)) n₀
        (4 ^ (j + 1)) j w sample R :=
  rows_law_groups hA t (Real.sq_sqrt (by exact_mod_cast hqSq.le)).symm
    n₀ (standardOrder m) M j w R sample rfl

end Matrix

#print axioms decoded
#print axioms mem_decoded
#print axioms mem_map_symm
#print axioms card_decoded
#print axioms decoded_nil
#print axioms decoded_select_eq_table
#print axioms law_of_score
#print axioms rows_law_coords
#print axioms decoded_rows_eq_table
#print axioms rows_law
#print axioms rows_law_groups
#print axioms mem_support_iff
#print axioms support_finite
#print axioms rows_correct_iff
#print axioms build_law

end CVPRelease.TableRows
