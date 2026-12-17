import ExactCVP.NetIsolation
import GDD.External.SD16.KernelRational
import GDD.Prob.Kernel

/-! # Integer replies to rational kernel queries

The service contract compares squared lengths in rational arithmetic. The geometric
lemmas below identify this event with exact Euclidean shortestness and identify the
direction in the original basis, including when there are ties.
-/

namespace CVPRelease.Forced

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob
open scoped Matrix

abbrev RatMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev IntMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {n p : ℕ}

/-- A single rank-`n` kernel. Its behavior on singular matrices is unrestricted. -/
abbrev Solver (n : ℕ) := RatMatrix n → PMF (Coeff n)

/-- The squared Euclidean length of the rational column product. -/
def imageSq (Q : RatMatrix n) (c : Coeff n) : ℚ :=
  ∑ i, (Q *ᵥ fun j => (c j : ℚ)) i ^ 2

/-- All nonzero coefficient vectors attaining the minimum are successes. -/
def exactReplies (Q : RatMatrix n) : Set (Coeff n) :=
  {c | c ≠ 0 ∧ ∀ d : Coeff n, d ≠ 0 → imageSq Q c ≤ imageSq Q d}

/-- Only the mass of the success event is constrained, separately for each legal basis. -/
def Reliable (S : Solver n) : Prop :=
  ∀ Q : RatMatrix n, Q.det ≠ 0 → (2 : ℝ) / 3 ≤ eventProb (S Q) (exactReplies Q)

/-- Euclidean length in `Basis.ofRat` is computed on the image, in the ambient space. -/
theorem norm_sq_ofRat (Q : RatMatrix n) (hQ : Q.det ≠ 0) (c : Coeff n) :
    ‖(Basis.ofRat Q hQ).point c‖ ^ 2 = (imageSq Q c : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, imageSq, Rat.cast_sum]
  simp only [Basis.ofRat_point_apply, Rat.cast_pow]

theorem norm_ofRat (Q : RatMatrix n) (hQ : Q.det ≠ 0) (c : Coeff n) :
    ‖(Basis.ofRat Q hQ).point c‖ = Real.sqrt (imageSq Q c : ℝ) := by
  rw [← norm_sq_ofRat Q hQ, Real.sqrt_sq (norm_nonneg _)]

/-- Equivalence with shortestness among *all* nonzero lattice points. -/
theorem exactReplies_iff (Q : RatMatrix n) (hQ : Q.det ≠ 0) (c : Coeff n) :
    c ∈ exactReplies Q ↔
      IsShortest (Basis.ofRat Q hQ).points ((Basis.ofRat Q hQ).point c) := by
  let A := Basis.ofRat Q hQ
  have cmp (d : Coeff n) : imageSq Q c ≤ imageSq Q d ↔ ‖A.point c‖ ≤ ‖A.point d‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofRat, norm_sq_ofRat,
      Rat.cast_le]
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨A.point_mem c, (point_ne_zero_iff A c).mpr hc, ?_⟩
    intro w hw hw0
    obtain ⟨d, rfl⟩ := A.mem_points_iff.mp hw
    exact (cmp d).mp (hmin d ((point_ne_zero_iff A d).mp hw0))
  · intro hc
    exact ⟨(point_ne_zero_iff A c).mp hc.ne_zero, fun d hd =>
      (cmp d).mpr (hc.minimal _ (A.point_mem d) ((point_ne_zero_iff A d).mpr hd))⟩

/-- The queried basis keeps the columns in precisely the order used for decoding. -/
def query (B : RatMatrix n) (D : IntMatrix n) : RatMatrix n :=
  B * (Int.castRingHom ℚ).mapMatrix D

variable {B : RatMatrix n} {z : GFH.Residues n p} {D : IntMatrix n}

theorem query_eq (B : RatMatrix n) (hD : kernelChange z = some D) :
    rationalKernelQuery B z = some (query B D) := by
  rw [rationalKernelQuery, hD]
  rfl

/-- Every issued query has the input rank and presents exactly the congruence kernel.
This holds for every positive modulus. -/
theorem query_legal [NeZero p] (hB : B.det ≠ 0) (hD : kernelChange z = some D) :
    ∃ hQ : (query B D).det ≠ 0,
      (Basis.ofRat (query B D) hQ).points = kernelLattice (Basis.ofRat B hB) z :=
  rationalKernelQuery_correct hB (query_eq B hD)

/-- Equality of points for the actual integer map, stronger than equality of lattices. -/
theorem query_point (hB : B.det ≠ 0) (hQ : (query B D).det ≠ 0) (c : Coeff n) :
    (Basis.ofRat (query B D) hQ).point c = (Basis.ofRat B hB).point (D *ᵥ c) := by
  ext i
  rw [Basis.ofRat_point_apply, Basis.ofRat_point_apply, query, ← Matrix.mulVec_mulVec]
  have he : (Int.castRingHom ℚ).mapMatrix D *ᵥ (fun j => (c j : ℚ)) =
      fun j => ((D *ᵥ c) j : ℚ) :=
    funext fun j => ((Int.castRingHom ℚ).map_mulVec D c j).symm
  rw [he]

theorem query_norm_sq [NeZero p] (hB : B.det ≠ 0) (hD : kernelChange z = some D)
    (c : Coeff n) :
    ‖(Basis.ofRat B hB).point (D *ᵥ c)‖ ^ 2 = (imageSq (query B D) c : ℝ) := by
  obtain ⟨hQ, _⟩ := query_legal hB hD
  rw [← query_point hB hQ, norm_sq_ofRat]

/-- A shortest reply in query coordinates is exactly a shortest kernel vector after
multiplication by `D`. No support or membership assumption is needed. -/
theorem exact_kernel_iff [NeZero p] (hB : B.det ≠ 0) (hD : kernelChange z = some D)
    (c : Coeff n) :
    c ∈ exactReplies (query B D) ↔
      IsShortest (kernelLattice (Basis.ofRat B hB) z) ((Basis.ofRat B hB).point (D *ᵥ c)) := by
  obtain ⟨hQ, hL⟩ := query_legal hB hD
  rw [exactReplies_iff _ hQ, hL, query_point hB hQ]

@[simp] theorem coreCoords_zero : coreCoords (0 : Coeff n) = 0 := by
  have hu : CvprFasterSVP.GDD26.primitiveCoeffs (0 : Coeff n) = 0 := by
    funext i
    simp [CvprFasterSVP.GDD26.primitiveCoeffs]
  simp [coreCoords, hu, firstNonzero_eq_none_iff.mpr (rfl : (0 : Coeff n) = 0)]

/-- Normalize in the original coordinates, with zero mapped to zero. -/
def decode (D : IntMatrix n) (c : Coeff n) : Coeff n := coreCoords (D *ᵥ c)

@[simp] theorem decode_zero (D : IntMatrix n) : decode D 0 = 0 := by
  simp [decode]

/-- The coordinates used by the geometric tie rule are the supplied coordinates. -/
theorem replyDirection_point (A : Basis n) (x : Coeff n)
    (hx : IsShortest (kernelLattice A z) (A.point x)) :
    (replyDirection A hx).val = coreCoords x := by
  rw [replyDirection_eq]
  change coreCoords (A.coords.symm (A.coords x)) = coreCoords x
  rw [Equiv.symm_apply_apply]

/-- On a forced residue every exact reply, of either sign and for any tie choice,
passes the squared-length bound and decodes to the same canonical direction. -/
theorem forced_decode [Fact p.Prime] (hB : B.det ≠ 0) (hD : kernelChange z = some D)
    {r : ℝ} {y : Direction n} (hf : Net.Forced (Basis.ofRat B hB) r y z)
    {c : Coeff n} (hc : c ∈ exactReplies (query B D)) :
    (imageSq (query B D) c : ℝ) ≤ r ^ 2 ∧ decode D c = y.val := by
  have hw := (exact_kernel_iff hB hD c).mp hc
  obtain ⟨hlen, hy⟩ := hf _ hw
  rw [query_norm_sq hB hD] at hlen
  exact ⟨hlen, (replyDirection_point _ _ hw).symm.trans (congrArg Subtype.val hy)⟩

end CVPRelease.Forced
