import ExactCVP.ReleaseRect
import ExactCVP.ReleaseResidue
import ExactCVP.ReleaseGridMatrix
import CVP.NetMass

/-! # A single scale-independent weak sampler from the stand-alone SVP program -/
noncomputable section
namespace CVPRelease.Weak
open CVP CVP.FixedMoves CVP.ListCard CVP.RankGap CVP.GaussianMass CVP.NetMass
open GDD.Prob CVP.Parameters
open scoped Classical BigOperators

variable {m n : ℕ} (A : Spec.Basis m n) (S : FasterSVP.RAM.Program) (T : Cost)

/-- One full-modulus rejection word. Even a single attempt retains half of
the mass of every event. Zero doubles as an explicit extra move. -/
def draw (H : ℕ) : PMF (Spec.Coeff n) :=
  (Mixture.run (Residue.paddedDraws n H 1) (Rect.kernel A S T) H).map Mixture.orZero

def points (H : ℕ) : PMF (Ambient m) := (draw A S T H).map (point A)

def tax (H : ℕ) : ℕ := 9437184 * (H+17) * Range.binCount H ^ 2

theorem tax_pos (H : ℕ) : 0 < tax H := by
  unfold tax Range.binCount
  exact Nat.mul_pos (by omega) (pow_pos (Nat.two_pow_pos _) _)

theorem retain (H : ℕ) (U : Set (Ambient m)) :
    1/2 * eventProb (Rect.points A S T H) U ≤ eventProb (points A S T H) U := by
  rw [Rect.points, Rect.coefficients, Rect.trial_eq_law, points, draw,
    eventProb_map, eventProb_map, eventProb_map, eventProb_map]
  have h := Residue.paddedLaw_ge (Rect.kernel A S T) H 1
    (Mixture.orZero ⁻¹' (point A ⁻¹' U))
  rwa [pow_one, show (1:ℝ) - 1/2 = 1/2 by norm_num] at h

def height (u : ℕ) := Rect.ballExponent n (Spec.svpBits A).length u

variable {S} {ρ : ℝ} (hA : LinearIndependent ℚ A.col) (hS : Spec.ExactSVP S ρ)

include hA hS in
theorem rank_bound (u : ℕ) (x : Ambient m) (hx : x ∈ lattice A) (hne : x ≠ 0)
    (hu : ‖x‖ ≤ (2:ℝ)^u) :
    1 / ((tax (height A u):ℝ) * Mixture.coeffCount (point A) x) ≤
      (points A S (Rect.cost hS) (height A u) x).toReal := by
  have keep := retain A S (Rect.cost hS) (height A u) {x}
  rw [eventProb_singleton,eventProb_singleton] at keep
  have bound := Rect.points_rank_ball A hA hS u x hx hne hu
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 1/2)).trans keep)
  unfold tax height
  push_cast
  rw [← mul_div_mul_comm,one_mul]
  apply le_of_eq
  congr 1
  ring

private theorem atom_bound {α : Type*} (f : α → Ambient m)
    {σ : ℝ} (hf : Summable fun i => weight σ (f i)) (i : α) :
    let B := {j | ‖f j‖ ≤ ‖f i‖}
    0 < B.ncard ∧ (B.ncard:ℝ) * weight σ (f i) ≤ ∑' j, weight σ (f j) := by
  intro B
  have lo (j : α) (hj : j ∈ B) : weight σ (f i) ≤ weight σ (f j) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hj 2)
      (neg_nonpos.mpr Real.pi_pos.le)
  have small := hf.tendsto_cofinite_zero.eventually (gt_mem_nhds (weight_pos σ (f i)))
  have fin : B.Finite := (Filter.mem_cofinite.mp small).subset fun j hj => not_lt.mpr (lo j hj)
  refine ⟨Set.ncard_pos fin |>.mpr ⟨i,show ‖f i‖ ≤ ‖f i‖ from le_rfl⟩, ?_⟩
  calc
    _ = ∑ _j ∈ fin.toFinset, weight σ (f i) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card B fin]
    _ ≤ ∑ j ∈ fin.toFinset, weight σ (f j) :=
      Finset.sum_le_sum fun j hj => lo j (fin.mem_toFinset.mp hj)
    _ ≤ _ := hf.sum_le_tsum _ (fun _ _ => (weight_pos ..).le)

include hA hS in
/-- Uniform for every analysis width. The sampling program has no width input. -/
theorem gaussian_atom (u : ℕ) {σ : ℝ} (hs : 0 < σ)
    (x : groupOf A) (hne : (x:Ambient m) ≠ 0) (hu : ‖(x:Ambient m)‖ ≤ (2:ℝ)^u) :
    weight σ (x:Ambient m) / mass (groupOf A : Set (Ambient m)) σ ≤
      (tax (height A u):ℝ) * (points A S (Rect.cost hS) (height A u) x).toReal := by
  obtain ⟨b, hb⟩ := Grid.matrix_coords A hA
  have sum : Summable (fun i => weight σ (point A i)) := by
    have ht : Summable (fun y : groupOf A => weight σ (y:Ambient m)) := finite_mass _ hs
    exact (ht.comp_injective b.symm.injective).congr fun i => by simp [hb]
  have mass_eq : (∑' j, weight σ (point A j)) = mass (groupOf A:Set (Ambient m)) σ := by
    refine Eq.trans ?_ (b.symm.toEquiv.tsum_eq (fun y : groupOf A => weight σ (y:Ambient m)))
    exact tsum_congr fun j => congrArg (weight σ) (hb j).symm
  have h := atom_bound (point A) sum (b x)
  have hx : point A (b x) = (x:Ambient m) := (hb (b x)).symm.trans (by simp)
  rw [hx, mass_eq] at h
  let c := Mixture.coeffCount (point A) (x:Ambient m)
  have hc : (0:ℝ) < c := Nat.cast_pos.mpr h.1
  have ht : (0:ℝ) < tax (height A u) := Nat.cast_pos.mpr (tax_pos _)
  refine le_trans (b := 1 / (c:ℝ)) ?_ ?_
  · rw [div_le_div_iff₀ (mass_pos (finite_mass _ hs)) hc, one_mul, mul_comm]
    exact h.2
  · have low := rank_bound A hA hS u x x.property hne hu
    have e : 1 / (c:ℝ) = (tax (height A u):ℝ) *
        (1 / ((tax (height A u):ℝ) * c)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left low ht.le

end CVPRelease.Weak
