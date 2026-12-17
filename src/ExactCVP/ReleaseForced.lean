import ExactCVP.NetIsolation
import GDD.External.SD16.KernelRational
import GDD.Prob.Kernel
import ExactCVP.ReleaseForcedProgram
import ExactCVP.ReleaseForcedSigned

/-! # A single noisy SVP service for direction isolation

* `Reliable` constrains the probability of the exact coefficient event on each
  nonsingular input. `exists_noisy_solver` demonstrates that errors may have positive mass.
* `prepare_legal` and `program_output` connect the executable single-call program
  to the mathematical law `output` for every positive modulus.
* `forced_iff` identifies the geometric tie condition with the coefficient test.
  `forced_probability` supplies the conditional hypothesis of `Net.noisy_direction`.
* `noisy_direction` gives the uniform mean, `program_noisy_direction` gives the same
  result directly on the program's point masses, and `directionLaw_lower` includes
  uniform sampling inside the PMF.
* `signed_direction`, `signed_exact`, and `signed_point_rank` treat an independent
  integer multiplier.
-/

namespace CVPRelease.Forced

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob
open scoped Matrix

variable {n p : ℕ} {B : RatMatrix n} {z : GFH.Residues n p} {D : IntMatrix n}

/-- The raw integer image always satisfies the congruence, including on an
unsuccessful service reply. Dividing out the gcd need not preserve it. -/
theorem image_congruence [NeZero p] (hD : kernelChange z = some D) (c : Coeff n) :
    kernelCongruence z (D *ᵥ c) = 0 :=
  ((kernelChange_correct hD).2 _).mpr ⟨c, rfl⟩

/-- The coefficient test accounts for all shortest vectors of the kernel,
including ties that might never be sampled by the service. -/
theorem forced_iff [Fact p.Prime] (hB : B.det ≠ 0) (hD : kernelChange z = some D)
    (r : ℝ) (y : Direction n) :
    Net.Forced (Basis.ofRat B hB) r y z ↔
      ∀ c ∈ exactReplies (query B D),
        (imageSq (query B D) c : ℝ) ≤ r ^ 2 ∧ decode D c = y.val := by
  refine ⟨fun hf _ hc => forced_decode hB hD hf hc, ?_⟩
  intro all w hw
  obtain ⟨hQ, hL⟩ := query_legal hB hD
  have hm : w ∈ (Basis.ofRat (query B D) hQ).points := by rw [hL]; exact hw.mem
  obtain ⟨c, hc⟩ := (Basis.ofRat _ hQ).mem_points_iff.mp hm
  rw [query_point hB hQ] at hc
  subst w
  obtain ⟨hlen, hy⟩ := all c ((exact_kernel_iff hB hD c).mpr hw)
  rw [query_norm_sq hB hD]
  exact ⟨hlen, Subtype.ext ((replyDirection_point _ _ hw).trans hy)⟩

/-- Restricting the service to its legal domain loses no information about the
output law. In particular, any two extensions off that domain are interchangeable. -/
theorem output_congr [NeZero p] (hB : B.det ≠ 0) (z : GFH.Residues n p)
    {S T : Solver n} (h : ∀ Q : RatMatrix n, Q.det ≠ 0 → S Q = T Q) :
    output S B z = output T B z := by
  cases hz : kernelChange z with
  | none => rw [output_none S B hz, output_none T B hz]
  | some D =>
    obtain ⟨hQ, _⟩ := query_legal hB hz
    rw [output_some S B hz, output_some T B hz, h _ hQ]

/-- In every positive rank there is a single service at the reliability threshold
which also assigns mass `1/3` to the invalid zero reply on every legal input.
This is an existence result, separate from the executable reduction. -/
theorem exists_noisy_solver (hn : 1 ≤ n) :
    ∃ S : Solver n, Reliable S ∧ ∀ Q : RatMatrix n, Q.det ≠ 0 →
      eventProb (S Q) (exactReplies Q) = 2 / 3 ∧ eventProb (S Q) {0} = 1 / 3 := by
  have exists_reply (Q : RatMatrix n) : ∃ c : Coeff n, Q.det ≠ 0 → c ∈ exactReplies Q := by
    by_cases hQ : Q.det ≠ 0
    · let A := Basis.ofRat Q hQ
      obtain ⟨w, hw, hw0, hwmin⟩ :=
        GFH.firstMinimum_attained A.points (GFH.basis_has_nonzero_point A hn)
      obtain ⟨c, rfl⟩ := A.mem_points_iff.mp hw
      exact ⟨c, fun _ => (exactReplies_iff Q hQ c).mpr
        ⟨hw, hw0, fun v hv hv0 => hwmin.le.trans (GFH.firstMinimum_le_norm hv hv0)⟩⟩
    · exact ⟨0, fun h => (hQ h).elim⟩
  choose c hc using exists_reply
  let coin : PMF Bool := PMF.ofFintype
    (fun b => ENNReal.ofReal (if b then (2 : ℝ) / 3 else 1 / 3)) (by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let S : Solver n := fun Q => coin.map (fun b => if b then c Q else 0)
  have spec (Q : RatMatrix n) (hQ : Q.det ≠ 0) :
      eventProb (S Q) (exactReplies Q) = 2 / 3 ∧ eventProb (S Q) {0} = 1 / 3 := by
    have hs := hc Q hQ
    have hz : (0 : Coeff n) ∉ exactReplies Q := fun h => h.1 rfl
    have he : (fun b : Bool => if b then c Q else 0) ⁻¹' exactReplies Q = {true} := by
      ext b
      cases b <;> simp [hs, hz]
    have he0 : (fun b : Bool => if b then c Q else 0) ⁻¹' ({0} : Set (Coeff n)) = {false} := by
      ext b
      cases b <;> simp [hs.1]
    dsimp only [S]
    rw [eventProb_map, he, eventProb_map, he0, eventProb_singleton, eventProb_singleton]
    simp only [coin, PMF.ofFintype_apply, Bool.false_eq_true, ite_true, ite_false]
    exact ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  exact ⟨S, fun Q hQ => (spec Q hQ).1.ge, spec⟩

/-- End-to-end bound for the arithmetic program, measured directly by the mass of
`y.val` in the returned PMF. There is one fixed service for all residues. -/
theorem program_noisy_direction [Fact p.Prime] (S : Solver n) (hS : Reliable S)
    (B : RatMatrix n) (hB : B.det ≠ 0) (r : ℝ) (y : Direction n) (hn : 1 ≤ n)
    (hr : firstMinimum (Basis.ofRat B hB).points ≤ r)
    (hp : 32768 * Net.need (Basis.ofRat B hB) r ≤ p)
    (hy : y ∈ directionBall (Basis.ofRat B hB) r) :
    1 / (3 * (p : ℝ)) ≤
      (∑ z : GFH.Residues n p,
        (program B z PMF.pure PMF.map S y.val).toReal) /
          (Fintype.card (GFH.Residues n p) : ℝ) := by
  simpa only [program_output, eventProb_singleton] using
    noisy_direction S B hS hB r y hn hr hp hy

end CVPRelease.Forced
