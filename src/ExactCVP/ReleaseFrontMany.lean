import ExactCVP.ReleaseFrontTrial

/-!
# Independent whole-tree repetitions for the original lattice

A history contains the matrices as well as the ordered batches. We factor
only the event that one fixed target is missed in every run.
-/

noncomputable section
namespace CVPRelease.Front

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.ParityMass CVP.GaussianMass
open GDD.Prob

variable {d m n k N w a₀ B R ℓ u : ℕ}
    {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (b : L ≃+ Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) {s : ℝ}

/-- The roots need only contain a valid increment for each target. -/
def Covers (A : Finset L) (s : ℝ) (d : ℕ) (xs : List (Vec n)) : Prop :=
  ∀ v ∈ A, Hit b v s d xs

theorem hit_roots_iff (v : L) (h : List (Run d m N n)) :
    Hit b v s d (roots e b order a₀ w h) ↔ ∃ r ∈ h, Hit b v s d (one e b order a₀ w r) := by
  constructor
  · rintro ⟨z, hz, inc⟩
    obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
    exact ⟨r, hr, z, hz, inc⟩
  · rintro ⟨r, hr, z, hz, inc⟩
    exact ⟨z, List.mem_flatMap.mpr ⟨r, hr, hz⟩, inc⟩

variable (μ : PMF (Run d m N n))

/-- This holds on all supported histories, including histories of entirely bad shears. -/
theorem roots_length_of_mem {h : List (Run d m N n)} (hh : h ∈ (iidList μ R).support) :
    (roots e b order a₀ w h).length ≤ R * cap a₀ d w := by
  rw [← Routed.same_iid] at hh
  simpa only [Poisson.iid_length μ R h hh] using roots_length e b order a₀ w h

/-- Exact miss probability, also when R is zero. -/
theorem miss_eq (v : L) (R : ℕ) :
    eventProb (iidList μ R) {h | ¬ Hit b v s d (roots e b order a₀ w h)} =
      (1 - eventProb μ {r | Hit b v s d (one e b order a₀ w r)}) ^ R := by
  rw [← eventProb_compl, ← Cover.iid_all]
  congr 1
  ext h
  simp [hit_roots_iff]

/-- A union bound over targets. Hits in one tree can be arbitrarily correlated. -/
theorem failure_of_single (A : Finset L) (R : ℕ)
    (hit : ∀ v ∈ A, 1/32 ≤ eventProb μ {r | Hit b v s d (one e b order a₀ w r)}) :
    eventProb (iidList μ R) {h | ¬ Covers b A s d (roots e b order a₀ w h)} ≤
      A.card * (31/32 : ℝ)^R := by
  classical
  let miss := fun v : L => {h : List (Run d m N n) | ¬ Hit b v s d (roots e b order a₀ w h)}
  have eq : {h : List (Run d m N n) | ¬ Covers b A s d (roots e b order a₀ w h)} =
      ⋃ v ∈ A, miss v := by
    ext h
    simp [Covers, miss]
  rw [eq]
  refine (eventProb_biUnion_le _ A miss).trans ?_
  calc
    _ ≤ ∑ _v ∈ A, (31/32 : ℝ)^R := by
      refine Finset.sum_le_sum fun v hv => ?_
      unfold miss
      rw [miss_eq]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (eventProb_le_one ..)) (by linarith only [hit v hv]) _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- An exponential version with no size or positivity restrictions. -/
theorem exponential (a R : ℕ) :
    a * (31/32 : ℝ)^R ≤ a * Real.exp (-(R:ℝ)/32) := by
  rw [show -(R:ℝ)/32 = (R:ℝ) * (-1/32) by ring, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (-1/32)]) _) (Nat.cast_nonneg _)

/-- The integer schedule needs only an upper bound on the binary logarithm
of the number of targets. Its error is at most exp(-u), hence also 2⁻ᵘ. -/
theorem schedule {a : ℕ} (size : a ≤ 2^ℓ) (reps : 32*(ℓ+u) ≤ R) :
    a * (31/32 : ℝ)^R ≤ Real.exp (-(u:ℝ)) := by
  have h : 32*((ℓ:ℝ)+u) ≤ R := by exact_mod_cast reps
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (exponential a R).trans ?_
  calc
    _ ≤ Real.exp ((ℓ:ℝ)*1) * Real.exp (-(R:ℝ)/32) := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right
        ((show (a:ℝ) ≤ 2^ℓ by exact_mod_cast size).trans
          (pow_le_pow_left₀ (by norm_num) he ℓ)) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith only [h]

theorem schedule_dyadic {a : ℕ} (size : a ≤ 2^ℓ) (reps : 32*(ℓ+u) ≤ R) :
    a * (31/32 : ℝ)^R ≤ 1/(2:ℝ)^u := by
  refine (schedule size reps).trans ?_
  rw [Real.exp_neg, ← one_div, show Real.exp (u:ℝ) = Real.exp 1 ^ u by
    rw [← Real.exp_nat_mul, mul_one]]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _)

variable [NeZero N] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]
    (t : E) (sample : Sampler d m n B)

/-- One common law for the entire finite target set. Each repetition resamples
both the shear and the batch, with arbitrary samplers on bad shears. -/
theorem many (A : Finset L) (R : ℕ) (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d) (hs : 0 < s)
    (lower : 16*(d:ℝ) ≤ logRatio L s) (upper : logRatio L s ≤ 17*(d:ℝ))
    (output : ratio L (-t) s ≤ (2:ℝ)^a₀)
    (near : ∀ v ∈ A, Neighborhood.excess (offset L (-t)) s (-t + v) ≤ d)
    (prec : Precise e b t sample hs k w) :
    eventProb (iidList (trial N k w sample) R)
      {h | ¬ Covers b A s d (roots e b order a₀ w h)} ≤ A.card * (31/32 : ℝ)^R :=
  failure_of_single e b order _ A R fun v hv =>
    single e b order t sample v hk hN hw hd hs lower upper output (near v hv) prec

/-- Joint success and list budget at the explicit repetition count. -/
theorem coverage (A : Finset L) (size : A.card ≤ 2^ℓ) (reps : 32*(ℓ+u) ≤ R)
    (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d) (hs : 0 < s)
    (lower : 16*(d:ℝ) ≤ logRatio L s) (upper : logRatio L s ≤ 17*(d:ℝ))
    (output : ratio L (-t) s ≤ (2:ℝ)^a₀)
    (near : ∀ v ∈ A, Neighborhood.excess (offset L (-t)) s (-t + v) ≤ d)
    (prec : Precise e b t sample hs k w) :
    1 - Real.exp (-(u:ℝ)) ≤ eventProb (iidList (trial N k w sample) R)
      {h | let xs := roots e b order a₀ w h
           xs.length ≤ R * cap a₀ d w ∧ Covers b A s d xs} := by
  have hf := (many e b order t sample A R hk hN hw hd hs lower upper output near prec).trans
    (schedule size reps)
  rw [← sub_le_sub_iff_left (a := (1:ℝ)), sub_sub_cancel, ← eventProb_compl]
  refine (eventProb_mono_support _ ?_).trans hf
  exact fun h hh ok => hh.1 ⟨roots_length_of_mem e b order _ hh.2, ok⟩

end CVPRelease.Front
