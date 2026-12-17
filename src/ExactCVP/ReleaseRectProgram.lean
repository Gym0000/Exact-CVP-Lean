import ExactCVP.ReleaseMixture
import ExactCVP.ReleaseIsometry
import ExactCVP.ReleaseWire

/-!
# A rectangular one-call direction program

All arithmetic uses the original rows. The saved integer change of coordinates
is used both to build the request and to interpret the service's coefficients.
The rank-zero case has no legal SVP call. The other rejection is the pivot
test in `Forced.computeChange`. No primality test or geometric data are used.
-/

namespace CVPRelease.Rect

open GDD.External GDD.External.SD16
open scoped Matrix

variable {m n p : ℕ} (A : Spec.Basis m n)

/-- Compute each entry by accumulating one row against one integer column. -/
def computeQuery (D : Forced.IntMatrix n) : Spec.Basis m n :=
  fun i j => (Forced.computeEntry (A i) (fun k => D k j)).toRat

/-- Skip empty rank and retain the change for decoding on an accepted pivot. -/
def prepare (z : GFH.Residues n p) : Option (Forced.IntMatrix n × Spec.Basis m n) :=
  if n = 0 then none else (Forced.computeChange z).map fun D => (D, computeQuery A D)

/-- Use the supplied service once on acceptance. The zero branch needs no service. -/
def program {R : Type*} (z : GFH.Residues n p)
    (pureResult : Coeff n → R) (mapResult : (Coeff n → Coeff n) → R → R)
    (service : Spec.Basis m n → R) : R :=
  match prepare A z with
  | none => pureResult (fun _ => 0)
  | some (D, Q) => mapResult (Forced.computeDecode D) (service Q)

variable {M : Type → Type} (d : Mixture.Draws n M)

/-- The same service works for all positive moduli and all residue vectors. -/
def serviceKernel (service : Spec.Basis m n → M (Coeff n)) : Mixture.Kernel n M :=
  fun _ _ z => program A z d.pure d.map service

/-- Both bin draws, the modulus offset, the residue draw and the signed multiplier.
The interface leaves the implementation of the draws to the caller. -/
def run (service : Spec.Basis m n → M (Coeff n)) (H : ℕ) : M (Option (Coeff n)) :=
  Mixture.run d (serviceKernel A d service) H

theorem computeQuery_eq (D : Forced.IntMatrix n) :
    computeQuery A D = A * (Int.castRingHom ℚ).mapMatrix D := by
  ext i j
  rw [Matrix.mul_apply]
  have he := Forced.computeEntry_spec (A i) (fun k => D k j)
  exact (Forced.Entry.toRat_eq _ he.1).trans he.2

/-- In positive square rank the rectangular program agrees with the previous
one for every result container, including both pivot branches. -/
theorem program_square {R : Type*} (B : Forced.RatMatrix n) (hn : 0 < n)
    (z : GFH.Residues n p) (pureResult : Coeff n → R)
    (mapResult : (Coeff n → Coeff n) → R → R) (solver : Forced.RatMatrix n → R) :
    program B z pureResult mapResult solver = Forced.program B z pureResult mapResult solver := by
  have he : prepare B z = Forced.prepare B z := by
    rw [prepare, ite_eq_right hn.ne']
    rfl
  rw [program, he, Forced.program]
  cases Forced.prepare B z with
  | none => rfl
  | some pair => obtain ⟨D, Q⟩ := pair; rfl

@[simp] theorem prepare_zero (B : Spec.Basis m 0) (z : GFH.Residues 0 p) :
    prepare B z = none := rfl

variable {z : GFH.Residues n p} {D : Forced.IntMatrix n} {Q : Spec.Basis m n}

theorem prepare_some_iff [NeZero p] :
    prepare A z = some (D, Q) ↔ 0 < n ∧ kernelChange z = some D ∧ Q = computeQuery A D := by
  rw [prepare, Forced.computeChange_eq]
  split
  · rename_i hn
    simp [hn]
  · rename_i hn
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨D', hD, he⟩
      cases he
      exact ⟨Nat.pos_of_ne_zero hn, hD, rfl⟩
    · rintro ⟨_, hD, rfl⟩
      exact ⟨D, hD, rfl⟩

theorem prepare_none_iff [NeZero p] :
    prepare A z = none ↔ n = 0 ∨ kernelChange z = none := by
  rw [prepare, Forced.computeChange_eq]
  split <;> simp_all

variable (service : Spec.Basis m n → M (Coeff n))

theorem serviceKernel_accepted [Mixture.PositiveModulus p] (h : prepare A z = some (D, Q)) :
    serviceKernel A d service p z = d.map (Forced.computeDecode D) (service Q) := by
  rw [serviceKernel, program, h]

theorem serviceKernel_rejected [Mixture.PositiveModulus p] (h : prepare A z = none) :
    serviceKernel A d service p z = d.pure (fun _ => 0) := by
  rw [serviceKernel, program, h]

/-- Exact semantics of the arithmetic for an accepted change, with no field assumption. -/
theorem serviceKernel_change [NeZero p] (hn : 0 < n) (hD : kernelChange z = some D) :
    serviceKernel A d service p z =
      d.map (Forced.decode D) (service (A * (Int.castRingHom ℚ).mapMatrix D)) := by
  have h := (prepare_some_iff A (Q := computeQuery A D)).mpr ⟨hn, hD, rfl⟩
  rw [serviceKernel_accepted A d service h, Forced.computeDecode_eq, computeQuery_eq]

end CVPRelease.Rect
