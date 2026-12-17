import ExactCVP.ReleaseShortRank
import ExactCVP.ReleaseNormal
import ExactCVP.ReleaseLeafTV

/-!
# Accounting for every lift of a suffix, with its true normalizer

A section, not a shortest lift, is enough. It can be the linear map
given by the suffix of the actual sheared basis. The proof also allows
a shared projected group whose presentation is independent of the shear.
-/
noncomputable section
namespace CVPRelease.Chart
open CVP CVP.RankGap CVP.IntegerAveraging CVP.ParityMass
open GDD.Prob
open scoped Classical ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P K L : AddSubgroup E} {S : Submodule ℝ E} {d n : ℕ}

structure Data (K P : AddSubgroup E) (S : Submodule ℝ E) (d : ℕ) where
  onto : ∀ x ∈ K, Sᗮ.starProjection x ∈ P
  representative : P → K
  projects : ∀ p : P, Sᗮ.starProjection (representative p : E) = (p:E)
  directions : (Fin d → ℤ) ≃+ slice K S

namespace Data
variable (a : Data K P S d)

def value (p : P) (z : Fin d → ℤ) : K :=
  ⟨(a.representative p:E) + (a.directions z:E),
    K.add_mem (a.representative p).property (a.directions z).property.1⟩

theorem project (p : P) (z : Fin d → ℤ) :
    Sᗮ.starProjection (a.value p z : E) = (p:E) := by
  change Sᗮ.starProjection ((a.representative p:E) + (a.directions z:E)) = _
  rw [map_add, a.projects, (ShortRank.projection_eq_zero_iff S _).mpr
    (a.directions z).property.2, add_zero]

def split : P × (Fin d → ℤ) ≃ K := by
  refine Equiv.ofBijective (fun y => a.value y.1 y.2) ⟨?_,?_⟩
  · rintro ⟨p,x⟩ ⟨q,y⟩ eq
    change a.value p x = a.value q y at eq
    have e : p = q := Subtype.ext ((a.project p x).symm.trans
      ((congrArg (fun r : K => Sᗮ.starProjection (r:E)) eq).trans (a.project q y)))
    subst q
    have same : (a.representative p:E)+(a.directions x:E) =
        (a.representative p:E)+(a.directions y:E) := congrArg Subtype.val eq
    exact Prod.ext rfl (a.directions.injective (Subtype.ext (add_left_cancel same)))
  · intro x
    let p : P := ⟨Sᗮ.starProjection x, a.onto x x.property⟩
    have hs : (x:E) - (a.representative p:E) ∈ S := by
      rw [← ShortRank.projection_eq_zero_iff, map_sub, a.projects]
      exact sub_self _
    let y : slice K S := ⟨(x:E)-(a.representative p:E),
      K.sub_mem x.property (a.representative p).property,hs⟩
    refine ⟨(p,a.directions.symm y), Subtype.ext ?_⟩
    change (a.representative p:E)+(a.directions (a.directions.symm y):E) = (x:E)
    rw [a.directions.apply_symm_apply]
    exact add_sub_cancel ..

/-- No assumption that the target lies in the lattice span. -/
theorem weight_pair (t : E) (s : ℝ) (p : P) (z : Fin d → ℤ) :
    weight s ((a.split (p,z):E)-t) =
      weight s (-Sᗮ.starProjection t + (p:E)) *
      weight s (S.starProjection ((a.representative p:E)-t) + (a.directions z:E)) := by
  let u := (a.representative p:E)-t
  have proj : Sᗮ.starProjection u = -Sᗮ.starProjection t + (p:E) := by
    unfold u
    rw [map_sub, a.projects, sub_eq_add_neg, add_comm]
  have orth := (S.mem_orthogonal' _).mp (Sᗮ.starProjection_apply_mem u) _
    (S.add_mem (S.starProjection_apply_mem u) (a.directions z).property.2)
  have eq : (a.split (p,z):E)-t =
      Sᗮ.starProjection u + (S.starProjection u + (a.directions z:E)) := by
    rw [← add_assoc, Submodule.starProjection_orthogonal_val, sub_add_cancel]
    change (a.representative p:E)+(a.directions z:E)-t =
      (a.representative p:E)-t+(a.directions z:E)
    abel
  rw [eq, ← proj, weight, weight, weight, ← Real.exp_add, norm_add_sq_real, orth,
    mul_zero, add_zero, mul_add, add_div]

end Data

variable (W : AddSubgroup L) (b : L ≃+ Vec n) (t : E) {s : ℝ}
    (a : Data (W.map L.subtype) P S d)

def lift (y : P × (Fin d → ℤ)) := Normal.coeff W b.toEquiv (a.split y)

theorem lift_injective : Function.Injective (lift W b a) := by
  intro i j h
  apply a.split.injective
  apply Subtype.ext
  have e := congrArg (fun y => (b.symm y : E)) h
  exact (Normal.decode_coeff W b (a.split i)).symm.trans (e.trans (Normal.decode_coeff W b (a.split j)))

theorem lift_range (z : Vec n) :
    z ∈ Set.range (lift W b a) ↔ b.symm z ∈ W := by
  rw [← Normal.mem_range_coeff W b]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨a.split y,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := a.split.surjective x
    exact ⟨y,rfl⟩

end CVPRelease.Chart
