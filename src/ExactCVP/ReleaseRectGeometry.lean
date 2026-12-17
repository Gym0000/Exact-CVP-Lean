import ExactCVP.ReleaseRectProgram

/-!
# Rectangular queries and forced replies

A single isometry for the input supplies the real basis for isolation.
The requests and the service's shortestness predicate stay rational.
-/

namespace CVPRelease.Rect

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob
open CVP.FixedMoves CVPBase.Distance
open scoped Matrix

variable {m n p : ℕ} (A : Spec.Basis m n) (hA : LinearIndependent ℚ A.col)
  {z : GFH.Residues n p} {D : Forced.IntMatrix n} {Q : Spec.Basis m n}

/-- The same norm witness works for every residue, modulus and coefficient. -/
theorem sameNorm : Mixture.SameNorm (Isometry.basis A hA) (point A) :=
  Isometry.basis_point_norm A hA

theorem computeQuery_point (D : Forced.IntMatrix n) (c : Coeff n) :
    point (computeQuery A D) c = point A (D *ᵥ c) := by
  rw [computeQuery_eq, Isometry.queryMatrix_point]

/-- In the original row space the request represents exactly the image of
the congruence kernel. This equality does not need column independence. -/
theorem prepare_lattice [NeZero p] (h : prepare A z = some (D, Q)) :
    lattice Q = point A '' {c | kernelCongruence z c = 0} := by
  obtain ⟨_, hD, rfl⟩ := (prepare_some_iff A).mp h
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, Forced.image_congruence hD c, (computeQuery_point A D c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := ((kernelChange_correct hD).2 c).mp hc
    exact ⟨a, computeQuery_point A D a⟩

/-- The rational score on the actual request is the intrinsic squared length. -/
theorem computeQuery_score (D : Forced.IntMatrix n) (c : Coeff n) :
    (squared (computeQuery A D) 0 c : ℝ) =
      ‖(Isometry.basis A hA).point (D *ᵥ c)‖ ^ 2 := by
  rw [← Isometry.point_norm_sq, computeQuery_point, sameNorm A hA _]

/-- An issued query is in the domain of the public solver. Its coefficient
event includes all minima of the kernel, even at a composite modulus. -/
theorem prepare_legal [NeZero p] (h : prepare A z = some (D, Q)) :
    0 < n ∧ kernelChange z = some D ∧ Q = A * (Int.castRingHom ℚ).mapMatrix D ∧
      LinearIndependent ℚ Q.col ∧
      ∀ c : Coeff n, Spec.Shortest Q c ↔
        IsShortest (kernelLattice (Isometry.basis A hA) z)
          ((Isometry.basis A hA).point (D *ᵥ c)) := by
  obtain ⟨hn, hD, rfl⟩ := (prepare_some_iff A).mp h
  rw [computeQuery_eq]
  exact ⟨hn, hD, rfl, Isometry.kernelChange_independent A hA hD,
    Isometry.kernelChange_shortest_iff A hA hD⟩

include hA in
/-- Equality of the two success sets, including exclusion of zero. -/
theorem shortestReplies_eq [NeZero p] (h : prepare A z = some (D, Q)) :
    Mixture.shortestReplies (point A) D = {c | Spec.Shortest Q c} := by
  have hgeom := (prepare_legal A hA h).2.2.2.2
  obtain ⟨_, hD, rfl⟩ := (prepare_some_iff A).mp h
  ext c
  constructor
  · exact fun hc => (hgeom c).mpr ((sameNorm A hA).shortest hD hc)
  · intro hc
    refine ⟨hc.1, fun d hd => ?_⟩
    rw [← computeQuery_point A D c, ← computeQuery_point A D d,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Isometry.point_norm_sq, Isometry.point_norm_sq, Rat.cast_le]
    exact hc.2 d hd

/-- Every exact coefficient reply obeys both the radius condition and the
direction condition. Conversely the coefficient test accounts for all ties. -/
theorem forced_iff [Fact p.Prime] (h : prepare A z = some (D, Q)) (r : ℝ) (y : Direction n) :
    Net.Forced (Isometry.basis A hA) r y z ↔
    ∀ c : Coeff n, Spec.Shortest Q c →
      (squared Q 0 c : ℝ) ≤ r ^ 2 ∧ Forced.computeDecode D c = y.val := by
  obtain ⟨_, hD, _, _, hgeom⟩ := prepare_legal A hA h
  obtain ⟨_, _, rfl⟩ := (prepare_some_iff A).mp h
  rw [Forced.computeDecode_eq]
  constructor
  · intro hf c hc
    have hw := (hgeom c).mp hc
    obtain ⟨hlen, hy⟩ := hf _ hw
    rw [computeQuery_score A hA]
    exact ⟨hlen, (Forced.replyDirection_point _ _ hw).symm.trans (congrArg Subtype.val hy)⟩
  · intro hall w hw
    obtain ⟨c, rfl⟩ := (Isometry.kernelChange_mem_iff _ hD w).mp hw.mem
    obtain ⟨hlen, hy⟩ := hall c ((hgeom c).mpr hw)
    rw [computeQuery_score A hA] at hlen
    exact ⟨hlen, Subtype.ext ((Forced.replyDirection_point _ _ hw).trans hy)⟩

/-- The exact-reply mass is a lower bound even with arbitrary error behavior. -/
theorem forced_mass [Fact p.Prime] (h : prepare A z = some (D, Q))
    {r : ℝ} {y : Direction n} (hf : Net.Forced (Isometry.basis A hA) r y z)
    (service : Spec.Basis m n → PMF (Coeff n)) :
    eventProb (service Q) {c | Spec.Shortest Q c} ≤
      eventProb (serviceKernel A (Mixture.exactDraws n) service p z) {y.val} := by
  rw [serviceKernel_accepted A _ service h]
  change _ ≤ eventProb ((service Q).map (Forced.computeDecode D)) _
  rw [Forced.computeDecode_eq, ← shortestReplies_eq A hA h]
  exact (sameNorm A hA).forced_mass ((prepare_some_iff A).mp h).2.1 hf (service Q)

/-- A transfer lemma for a single service, required only on issued requests.
There are no directions at rank zero. -/
theorem service_forces (service : Spec.Basis m n → PMF (Coeff n))
    (hs : ∀ {q : ℕ} [NeZero q] {w : GFH.Residues n q}
      {C : Forced.IntMatrix n} {B : Spec.Basis m n}, prepare A w = some (C, B) →
      (2 : ℝ) / 3 ≤ eventProb (service B) {c | Spec.Shortest B c}) :
    Mixture.Forces (serviceKernel A (Mixture.exactDraws n) service) (Isometry.basis A hA) := by
  intro q inst r y w hf
  have hn : 0 < n := Mixture.rank_pos_of_ne_zero
    ((point_ne_zero_iff (Isometry.basis A hA) _).mpr (primitive_ne_zero y.property.1))
  obtain ⟨C, hC⟩ := kernelChange_exists_of_prime w
  have h := (prepare_some_iff A (Q := computeQuery A C)).mpr ⟨hn, hC, rfl⟩
  exact (hs h).trans (forced_mass A hA h hf service)

end CVPRelease.Rect
