import ExactCVP.ReleaseIntegerReverseLaw

/-!
# Mass of a prescribed suffix

Projecting away earlier coordinates integrates them out, including all
their possible centers. The resulting factorization identifies the actual
conditional mass at every suffix of positive probability.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling

variable {d t : ℕ}

/-- Mask all positions of index strictly less than `t`. -/
def suffix (t : ℕ) (z : State d) : State d := fun j => if t ≤ j.val then z j else 0

theorem suffix_before (i : Fin d) : @suffix d (i.val + 1) = before i := by
  funext z j
  simp only [suffix, Reverse.before, Fin.lt_def, Nat.lt_iff_add_one_le]

private theorem suffix_snoc (ht : t ≤ d) (v : State d) (a : ℤ) :
    suffix t (Fin.snoc v a) = Fin.snoc (suffix t v) a := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [suffix, ht]
  · simp [suffix]

private theorem suffix_step (ht : t ≤ d) (μ : PMF ℤ) (K : ℤ → PMF (State d))
    (z : State (d + 1)) :
    ((μ.bind fun a => (K a).map fun v => Fin.snoc v a).map (suffix t)) (suffix t z) =
      μ (z (Fin.last d)) * ((K (z (Fin.last d))).map (suffix t)) (suffix t (Fin.init z)) := by
  have e := suffix_snoc ht (Fin.init z) (z (Fin.last d))
  rw [Fin.snoc_init_self] at e
  rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single (z (Fin.last d))]
  · simp only [PMF.map_comp, Function.comp_def, suffix_snoc ht, e]
    have hi : Function.Injective (fun v : State d => (Fin.snoc v (z (Fin.last d)) : State (d + 1))) :=
      fun _ _ h => by simpa using congrArg Fin.init h
    have h := GDD.Prob.map_apply_of_injective ((K (z (Fin.last d))).map (suffix t))
      hi (suffix t (Fin.init z))
    rw [PMF.map_comp] at h
    exact congrArg (μ (z (Fin.last d)) * ·) h
  · intro a ha
    have hne (v : State d) : suffix t z ≠ suffix t (Fin.snoc v a) := by
      rw [e, suffix_snoc ht]
      exact fun h => ha (Fin.snoc_injective2 h).2.symm
    simp [PMF.map_comp, PMF.map_apply, hne]

/-- Exact marginal for every cut, including the empty and the entire suffix. -/
theorem suffix_mass (k : Fin d → State d → PMF ℤ) (z : State d) (t : ℕ) :
    ((reversePMF 0 d k).map (suffix t)) (suffix t z) =
      ∏ j : Fin d, if t ≤ j.val then k j (before j z) (z j) else 1 := by
  induction d with
  | zero => simp [reversePMF, PMF.pure_map, PMF.pure_apply, Subsingleton.elim z (fun i => Fin.elim0 i)]
  | succ d ih =>
    by_cases ht : t ≤ d
    · rw [reversePMF, suffix_step ht, ih, Fin.prod_univ_castSucc, before_last,
        Fin.val_last, ite_eq_left ht, mul_comm]
      apply congrArg (· * k (Fin.last d) (fun _ => 0) (z (Fin.last d)))
      refine Finset.prod_congr rfl fun j _ => ?_
      have e := Reverse.before_snoc j (Fin.init z) (z (Fin.last d))
      rw [Fin.snoc_init_self] at e
      rw [e]
      rfl
    · have he (j : Fin (d + 1)) : ¬ t ≤ j.val := fun h => ht (h.trans (Fin.le_last j))
      have hconst : @suffix (d + 1) t = fun _ _ => 0 := by
        funext v j
        exact ite_eq_right (he j)
      simp [hconst, he]

/-- Specifying one additional coordinate multiplies the suffix mass by
its local kernel. This statement also holds for a null suffix. -/
theorem suffix_extend (k : Fin d → State d → PMF ℤ) (z : State d) (i : Fin d) :
    let μ := reversePMF 0 d k
    (μ.map (suffix i.val)) (suffix i.val z) =
      k i (before i z) (z i) * (μ.map (before i)) (before i z) := by
  dsimp only
  rw [← suffix_before, suffix_mass, suffix_mass]
  let f := fun j => k j (before j z) (z j)
  have he (j : Fin d) : (if i.val ≤ j.val then f j else 1) =
      (if i = j then f j else 1) * (if i.val + 1 ≤ j.val then f j else 1) := by
    by_cases h : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp only [ite_eq_right h, one_mul, show i.val ≤ j.val ↔ i.val + 1 ≤ j.val by omega]
  change (∏ j, if i.val ≤ j.val then f j else 1) =
    f i * ∏ j, if i.val + 1 ≤ j.val then f j else 1
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

theorem suffix_support (k : Fin d → State d → PMF ℤ) (z : State d) (i : Fin d) :
    before i z ∈ ((reversePMF 0 d k).map (before i)).support ↔
      ∀ j, i < j → z j ∈ (k j (before j z)).support := by
  rw [PMF.mem_support_iff, ← suffix_before, suffix_mass]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    PMF.mem_support_iff, Fin.lt_def, Nat.lt_iff_add_one_le]
  exact forall_congr' fun j => by by_cases h : i.val + 1 ≤ j.val <;> simp [h]

/-- Ratio of two nested marginal masses, conditioning on a positive suffix. -/
theorem conditional_mass (k : Fin d → State d → PMF ℤ) (z : State d) (i : Fin d)
    (hs : before i z ∈ ((reversePMF 0 d k).map (before i)).support) :
    let μ := reversePMF 0 d k
    (μ.map (suffix i.val)) (suffix i.val z) / (μ.map (before i)) (before i z) =
      k i (before i z) (z i) := by
  dsimp only
  rw [suffix_extend]
  exact ENNReal.mul_div_cancel_right ((PMF.mem_support_iff ..).mp hs) (PMF.apply_ne_top _ _)

variable {q : Fin d → ℚ}

/-- Every ideal suffix has positive mass, so the ratio always exists. -/
theorem ideal_suffix_support (hq : ∀ i, 0 < q i) (c : Fin d → State d → ℚ)
    (z : State d) (i : Fin d) :
    before i z ∈ ((reversePMF 0 d (idealKernel q c hq)).map (before i)).support := by
  apply (suffix_support ..).mpr
  intro j _
  rw [PMF.mem_support_iff, Reverse.idealKernel, scalarPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (div_pos (scalarWeight_pos _ _ _) (scalarTheta_pos
    (Real.sqrt_pos.mpr (by exact_mod_cast hq j)) _))).ne'

/-- Conditional Gaussian mass with normalization at the actual suffix. -/
theorem ideal_conditional_mass (hq : ∀ i, 0 < q i) (c : Fin d → State d → ℚ)
    (z : State d) (i : Fin d) :
    let μ := reversePMF 0 d (idealKernel q c hq)
    let s := Real.sqrt (q i : ℝ)
    let a : ℝ := c i (before i z)
    (μ.map (suffix i.val)) (suffix i.val z) / (μ.map (before i)) (before i z) =
      ENNReal.ofReal (scalarWeight s a (z i) / scalarTheta s a) := by
  dsimp only
  rw [conditional_mass _ _ _ (ideal_suffix_support hq c z i), Reverse.idealKernel, scalarPMF_apply]

/-- When the supplied center itself reads only the strict suffix, the
Gaussian product can be evaluated on the complete output vector. -/
theorem ideal_mass_of_suffix (hq : ∀ i, 0 < q i) (c : Fin d → State d → ℚ)
    (hc : ∀ i z v, (∀ j, i < j → z j = v j) → c i z = c i v) (z : State d) :
    reversePMF 0 d (idealKernel q c hq) z = ∏ i,
      ENNReal.ofReal (scalarWeight (Real.sqrt (q i : ℝ)) (c i z : ℝ) (z i) /
        scalarTheta (Real.sqrt (q i : ℝ)) (c i z : ℝ)) := by
  rw [ideal_mass]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hc i (before i z) z (fun j hj => ite_eq_left hj)]

#print axioms suffix
#print axioms suffix_before
#print axioms suffix_snoc
#print axioms suffix_step
#print axioms suffix_mass
#print axioms suffix_extend
#print axioms suffix_support
#print axioms conditional_mass
#print axioms ideal_suffix_support
#print axioms ideal_mass_of_suffix

end CVPRelease.IntegerReverse
