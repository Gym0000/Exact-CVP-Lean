import ExactCVP.ReleaseWeak

/-! # A witness scale is needed in the proof only -/
noncomputable section
namespace CVPRelease.Weak
open CVP CVP.FixedMoves CVP.ListCard CVP.RankGap CVP.GaussianMass CVP.NetMass
open GDD.Prob
open scoped Classical BigOperators

variable {m n d : ℕ} (A : Spec.Basis m n) {S : FasterSVP.RAM.Program} {ρ : ℝ}
    (hA : LinearIndependent ℚ A.col) (hS : Spec.ExactSVP S ρ)

include hA hS in
theorem gaussian_set (u : ℕ) {σ : ℝ} (hs : 0 < σ)
    (U : Set (groupOf A)) (nonzero : ∀ x ∈ U, (x:Ambient m) ≠ 0)
    (bound : ∀ x ∈ U, ‖(x:Ambient m)‖ ≤ (2:ℝ)^u) :
    prob (groupOf A) σ U ≤ (tax (height A u):ℝ) *
      eventProb (points A S (Rect.cost hS) (height A u)) (Subtype.val '' U) := by
  let μ := points A S (Rect.cost hS) (height A u)
  let L := groupOf A
  let f : U → Ambient m := fun x => x.val.val
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  have sc : Summable (fun x : U => weight σ (f x)) :=
    (show Summable (fun x : L => weight σ (x:Ambient m)) from finite_mass L hs).subtype _
  have sm : Summable (fun x : U => (μ (f x)).toReal) :=
    (summable_mass μ).comp_injective hf
  have mass_eq : eventProb μ (Subtype.val '' U) = ∑' x : U, (μ (f x)).toReal := by
    rw [eventProb_eq_tsum, ← tsum_subtype]
    exact ((Equiv.Set.image (@Subtype.val (Ambient m) (fun x => x ∈ L)) U
      Subtype.val_injective).tsum_eq (fun y => (μ y.val).toReal)).symm
  rw [mass_eq, prob, ← tsum_div_const, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (sc.div_const _) (sm.mul_left _)
  exact fun x => gaussian_atom A hA hS u hs x.val (nonzero _ x.property) (bound _ x.property)

def close (z : Ambient m) : Set (Spec.Coeff n) :=
  {c | ‖z-point A c‖ ≤ ‖z‖/5}

include hA hS in
theorem useful (u : ℕ) {q : ℚ} (hq : 0 < q) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hg : logRatio (groupOf A) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^u)
    (z : groupOf A) (hz : z ∈ centers (groupOf A) (Real.sqrt (q:ℝ)) d)
    (hne : (z:Ambient m) ≠ 0) :
    (1/2:ℝ) / (2:ℝ)^(132*d) ≤ (tax (height A u):ℝ) *
      eventProb (draw A S (Rect.cost hS) (height A u)) (close A z) := by
  let s := Real.sqrt (q:ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  obtain ⟨i, lo, hi⟩ := exists_scale hs (show Q s (z:Ambient m) ≤ 8*d from hz)
    (NetDepth.gap A z.property hne) (NetDepth.stopping_scale A d q hq.le)
  let σ := s / 2^i.val
  have hp : 0 < σ := by unfold σ; positivity
  have hl : σ ≤ s := div_le_self hs.le (one_le_pow₀ (by norm_num))
  have near := ideal (groupOf A) hp hl hg hd z lo hi
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv] at near
  have nz (x : groupOf A) (hx : x ∈ ball (groupOf A) z) : (x:Ambient m) ≠ 0 := by
    intro e
    change ‖(x:Ambient m) - (z:Ambient m)‖ ≤ _ at hx
    rw [e,zero_sub,norm_neg] at hx
    linarith [norm_pos_iff.mpr hne]
  have small (x : groupOf A) (hx : x ∈ ball (groupOf A) z) : ‖(x:Ambient m)‖ ≤ (2:ℝ)^u :=
    (length_bound hp hn hi hx).trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans room)
  refine (near.trans (gaussian_set A hA hS u hp _ nz small)).trans ?_
  rw [points, eventProb_map]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply eventProb_mono
  rintro c ⟨x, hx, he⟩
  change ‖(z:Ambient m) - point A c‖ ≤ _
  rw [norm_sub_rev, ← he]
  exact hx

end CVPRelease.Weak
