module

public import CvprVendor.GDD26.PreprocessingLemmas

@[expose] public section


/-!
# The bound chain in GDD26, Appendix A.4

## Modelling notes

All lattices and norms are the rational matrix API from `Problem`. The scalar
bound lemmas take the projected determinant estimate as an explicit hypothesis;
they do not assume the existence of a slide-reduction algorithm. Real powers
interpret the displayed exponents. The exact SVP lemma applies to any rational
rectangular basis, with the project's real infimum for successive minima.
-/

noncomputable section

namespace CvprFasterSVP.GDD26.A4Math

/-- **Proposition 3.2, proof in Appendix A.4:** "For d ≤ k, exact SVP gives the stronger bound ∥b∗i+1 ∥ ≤ λn (Γ)."
An exact shortest vector is bounded by every radius containing a nonzero lattice vector. -/
theorem isShortest_norm_le_radius {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {v u : Fin m → ℚ} (hv : IsShortest A v) (hu : u ∈ lattice A) (hu0 : u ≠ 0)
    {r : ℝ} (hr : norm u ≤ r) : norm v ≤ r := by
  apply le_trans _ hr
  apply Real.sqrt_le_sqrt
  exact_mod_cast hv.2.2 u hu hu0

/-- **Proposition 3.2, proof in Appendix A.4:** "If d ≤ k, use exact SVP on Λ."
The norm of an exact shortest vector equals the infimum defining `lambda1`. -/
theorem isShortest_norm_eq_lambda1 {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {v : Fin m → ℚ} (hv : IsShortest A v) : norm v = lambda1 A := by
  apply le_antisymm
  · apply le_csInf (show {r : ℝ | ∃ u ∈ lattice A, u ≠ 0 ∧ r = norm u}.Nonempty
      from ⟨norm v, v, hv.1, hv.2.1, rfl⟩)
    rintro r ⟨u, hu, hu0, rfl⟩
    exact isShortest_norm_le_radius hv hu hu0 le_rfl
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨u, _, _, rfl⟩
      exact Real.sqrt_nonneg _
    · exact ⟨v, hv.1, hv.2.1, rfl⟩

/-- **Proposition 3.2, proof in Appendix A.4:** "The projections of n independent vectors of length at most λn (Γ) span the remaining space."
The columns of any rectangular rational matrix belong to its column lattice. -/
theorem col_mem_lattice {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    col A j ∈ lattice A := by
  classical
  refine ⟨Pi.single j 1, ?_⟩
  have hc : (fun i => (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℚ)) =
      Pi.single j 1 := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  change A.mulVec (fun i => (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℚ)) = _
  rw [hc, Matrix.mulVec_single_one]
  rfl

/-- **Proposition 3.2, proof in Appendix A.4:** "Choose d independent projections."
A full-column-rank matrix supplies an independent family of bounded lattice vectors. -/
theorem successive_radius_nonempty {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (hA : FullColRank A) :
    {r : ℝ | ∃ v : Fin d → Fin m → ℚ, (∀ j, v j ∈ lattice A) ∧
      LinearIndependent ℚ v ∧ ∀ j, norm (v j) ≤ r}.Nonempty := by
  classical
  refine ⟨∑ j, norm (col A j), col A, col_mem_lattice A, hA, ?_⟩
  intro j
  exact Finset.single_le_sum (f := fun i : Fin d => norm (col A i))
    (fun i _ => Real.sqrt_nonneg _) (Finset.mem_univ j)

/-- **Proposition 3.2, proof in Appendix A.4:** "det(Λ)1/d ≤ λd (Λ) ≤ λn (Γ)."
The first minimum is bounded by the final minimum in positive rank. -/
theorem lambda1_le_succMin {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (hA : FullColRank A) (hd : 1 ≤ d) : lambda1 A ≤ succMin A d := by
  apply le_csInf (successive_radius_nonempty A hA)
  rintro r ⟨u, hu, hli, hr⟩
  let j : Fin d := ⟨0, by omega⟩
  apply le_trans (b := norm (u j)) _ (hr j)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨w, _, _, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨u j, hu j, hli.ne_zero j, rfl⟩

end CvprFasterSVP.GDD26.A4Math
