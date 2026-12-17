import ExactCVP.ReleaseReversePath

/-!
# Conditional masses and reachable suffixes

Masking the current and undrawn positions makes the product formula valid
even for functions that inspect the entire input vector. For reachability
it suffices to check the scalar supports strictly after the current index.
-/

namespace CVPRelease.Reverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits)

variable {d w p : ℕ} {q : Fin d → ℚ}

/-- Product of masses evaluated at the actual zero-filled states, without
a `ReadsSuffix` hypothesis on the original kernels. -/
theorem reversePMF_mass (k : Fin d → State d → PMF ℤ) (z : State d) :
    reversePMF 0 d k z = ∏ i, k i (before i z) (z i) := by
  induction d with
  | zero => simp [reversePMF, PMF.pure_apply, Subsingleton.elim z (fun i => Fin.elim0 i)]
  | succ d ih =>
    rw [reversePMF_succ_apply, ih, Fin.prod_univ_castSucc, before_last, mul_comm]
    apply congrArg (· * k (Fin.last d) (fun _ => 0) (z (Fin.last d)))
    apply Finset.prod_congr rfl
    intro i _
    have e := before_snoc i (Fin.init z) (z (Fin.last d))
    rw [Fin.snoc_init_self] at e
    rw [e]
    rfl

theorem program_mass (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (z : State d) :
    (Draw.uniform (Tape (tapeBits d w p))).map (program w p q c) z =
      ∏ i, kernel p q c i (before i z) (z i) := by
  rw [program_law hq hw hp, reversePMF_mass]

/-- In the ideal law each conditional Gaussian has its own normalizer. -/
theorem ideal_mass (hq : ∀ i, 0 < q i) (c : Fin d → State d → ℚ) (z : State d) :
    reversePMF 0 d (idealKernel q c hq) z = ∏ i,
      ENNReal.ofReal (scalarWeight (Real.sqrt (q i : ℝ)) (c i (before i z) : ℝ) (z i) /
        scalarTheta (Real.sqrt (q i : ℝ)) (c i (before i z) : ℝ)) := by
  rw [reversePMF_mass]
  simp only [idealKernel, scalarPMF_apply]

theorem reversePMF_support (k : Fin d → State d → PMF ℤ) (z : State d) :
    z ∈ (reversePMF 0 d k).support ↔ ∀ i, z i ∈ (k i (before i z)).support := by
  simp only [PMF.mem_support_iff, reversePMF_mass, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left]

/-- A positive-mass completion exists exactly when every prescribed later
draw has positive mass at its own prescribed suffix. -/
theorem reachable_suffix (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) :
    Reachable p q c i (before i z) ↔
      ∀ j, i < j → z j ∈ (kernel p q c j (before j z)).support := by
  let k := kernel p q c
  constructor
  · rintro ⟨v, hv, he⟩ j hj
    have hs (l : Fin d) (hl : i < l) : v l = z l := by
      simpa only [before, ite_eq_left hl] using congrFun he l
    have hb : before j v = before j z := before_congr fun l hl => hs l (hj.trans hl)
    have h := (reversePMF_support _ _).mp hv j
    rwa [hb, hs j hj] at h
  · intro h
    -- For the existence proof, keep the prescribed value whenever possible.
    have hex (j : Fin d) (v : State d) :
        ∃ a ∈ (k j v).support, z j ∈ (k j v).support → a = z j := by
      by_cases hj : z j ∈ (k j v).support
      · exact ⟨z j, hj, fun _ => rfl⟩
      · obtain ⟨a, ha⟩ := (k j v).support_nonempty
        exact ⟨a, ha, fun he => (hj he).elim⟩
    choose f hf hkeep using hex
    let v := loop (b := 0) d (fun j s _ => f j s) (fun _ _ => false)
    have hv (j : Fin d) : v j = f j (before j v) :=
      loop_apply (b := 0) (fun l s _ => f l s) (fun _ _ => false) j
    refine ⟨v, (reversePMF_support k v).mpr ?_, before_congr ?_⟩
    · intro j
      rw [hv]
      exact hf _ _
    · intro j
      induction j using WellFoundedGT.induction with
      | ind j ih =>
        intro hj
        have hb : before j v = before j z :=
          before_congr fun l hl => ih l hl (hj.trans hl)
        rw [hv, hb]
        exact hkeep _ _ (h j hj)

end CVPRelease.Reverse
