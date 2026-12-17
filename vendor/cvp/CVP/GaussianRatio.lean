module

public import CVP.GaussianFlatness
public import CVP.ParityMassLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity of the Gaussian parity ratio

The all-even numerator is the mass of the doubled subgroup. Its quotient
is binary, and the same comparison holds after smoothing by any positive
width. All ranks here refer to the real span, not the ambient dimension.
-/

@[expose] public section
noncomputable section
namespace CVP.GaussianMass
open RankGap
open ParityMass.Discrete (Tag representative representatives rank rank_eq_span)
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L] {s v : ℝ}

/-- Realize the same group intrinsically in a containing subspace. -/
def within (S : Submodule ℝ E) := L.comap S.subtype.toAddMonoidHom

variable (S : Submodule ℝ E)

def withinEquiv : slice L S ≃ within L S where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun y := ⟨y.val.val, y.property, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem within_discrete : DiscreteTopology (within L S) := by
  let K := AddSubgroup.toIntSubmodule L
  let _ : DiscreteTopology K := ‹DiscreteTopology L›
  exact ZLattice.comap_discreteTopology ℝ K (e := S.subtype)
    S.subtype.continuous_of_finiteDimensional S.subtype_injective

omit [DiscreteTopology L] [FiniteDimensional ℝ E] in
theorem within_mass (t : ℝ) : mass (slice L S : Set E) t = mass (within L S : Set S) t :=
  (withinEquiv L S).tsum_eq (fun x => weight t (x : S))

/-- Discharge the normalized mass comparison on every saturated prefix. -/
theorem slice_growth (hs : 0 < s) (hsv : s ≤ v) :
    mass (slice L S : Set E) v / v^finrank ℝ S ≤ mass (slice L S : Set E) s / s^finrank ℝ S := by
  let _ := within_discrete L S
  rw [within_mass, within_mass]
  exact normalized_mono (within L S) hs hsv

theorem intrinsic_growth (hs : 0 < s) (hsv : s ≤ v) :
    mass (L:Set E) v / v^rank L ≤ mass (L:Set E) s / s^rank L := by
  let V := Submodule.span ℝ (L:Set E)
  have sub : L ≤ V.toAddSubgroup := fun _ h => Submodule.subset_span h
  have h := slice_growth L V hs hsv
  rw [slice, inf_eq_left.mpr sub] at h
  rw [rank_eq_span]
  exact h

def twice : E →+ E where
  toFun x := x+x
  map_zero' := add_zero _
  map_add' x y := by abel

def doubles := L.map twice

def doubleEquiv : L ≃ doubles L := Equiv.ofBijective
  (fun x : L => (⟨(x:E)+x, (show (x:E)+x ∈ doubles L from ⟨x, x.property, rfl⟩)⟩ : doubles L))
  (by
    constructor
    · intro x y he
      apply Subtype.ext
      apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
      change (2:ℝ) • (x:E) = (2:ℝ) • (y:E)
      rw [two_smul, two_smul]
      exact congrArg Subtype.val he
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x,hx⟩, rfl⟩)

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem double_mass (s : ℝ) : mass (doubles L : Set E) s = mass (L:Set E) (s/2) := by
  rw [mass, mass]
  refine ((doubleEquiv L).tsum_eq (fun x => weight s (x:E))).symm.trans ?_
  refine tsum_congr fun x => ?_
  change weight s ((x:E)+x) = weight (s/2) (x:E)
  rw [← two_smul ℝ, weight, weight, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

theorem double_quotient : BinaryQuotient (doubles L) L (representative L) := by
  have sub : doubles L ≤ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact L.add_mem hx hx
  refine ⟨sub, fun a => ⟨_, a.property, rfl⟩, ?_⟩
  let e := Equiv.prodCongr (Equiv.refl (Tag L)) (doubleEquiv L).symm
  have eq : (fun p : Tag L × doubles L =>
      representative L p.1 + AddSubgroup.inclusion sub p.2) =
      (fun p : Tag L × L => representative L p.1 + (2 : ℕ) • p.2) ∘ e := by
    funext p
    rcases p with ⟨i,y⟩
    obtain ⟨x, rfl⟩ := (doubleEquiv L).surjective y
    change representative L i + AddSubgroup.inclusion sub (doubleEquiv L x) =
      representative L i + (2:ℕ) • (doubleEquiv L).symm (doubleEquiv L x)
    rw [Equiv.symm_apply_apply, two_nsmul]
    rfl
  rw [eq]
  exact (representatives L).comp e.bijective

/-- Larger widths can only decrease the all-even probability. -/
theorem even_anti (hs : 0 < s) (hsv : s ≤ v) :
    mass (L:Set E) (v/2) / mass (L:Set E) v ≤ mass (L:Set E) (s/2) / mass (L:Set E) s := by
  let K := doubles L
  have part := double_quotient L
  let _ : DiscreteTopology K :=
    DiscreteTopology.of_subset (s := (L:Set E)) (t := (K:Set E)) inferInstance part.sub
  have h := widen K L hs hsv (A := mass (L:Set E) s) (B := mass (K:Set E) s)
    (fun y => by rw [mul_comm, mul_comm (mass (K:Set E) s)]; exact part.upper hs y) 0
  rw [shift_zero, shift_zero] at h
  rw [div_le_div_iff₀ (mass_pos (finite_mass L (hs.trans_le hsv))) (mass_pos (finite_mass L hs)),
    ← double_mass, ← double_mass, mul_comm _ (mass (L:Set E) s)]
  exact h

def logRatio (s : ℝ) := Real.logb 2 (mass (L:Set E) s / mass (L:Set E) (s/2))

theorem logRatio_mono (hs : 0 < s) (hsv : s ≤ v) : logRatio L s ≤ logRatio L v := by
  have hv := hs.trans_le hsv
  have ws := mass_pos (finite_mass L hs)
  have wv := mass_pos (finite_mass L hv)
  have h := (div_le_div_iff₀ wv ws).mp (even_anti L hs hsv)
  have halfs := mass_pos (finite_mass L (half_pos hs))
  have halfv := mass_pos (finite_mass L (half_pos hv))
  apply Real.logb_le_logb_of_le (by norm_num) (div_pos ws halfs)
  rw [div_le_div_iff₀ halfs halfv, mul_comm (mass _ s), mul_comm (mass _ v)]
  exact h

end CVP.GaussianMass
