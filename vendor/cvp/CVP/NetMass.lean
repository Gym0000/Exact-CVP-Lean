module

public import CVP.DyadicMass
public import CVP.SampleWitness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian mass of one-fifth move balls

At a useful scale σ, translate the narrow Gaussian of width σ/16
by the desired move. Points beyond the energy cutoff are paid for by
the Gaussian at twice the narrow width. Both normalizers are controlled
by the single bound at the original width.
-/

@[expose] public section
noncomputable section
namespace CVP.NetMass
open GaussianMass RankGap

variable {E : Type*} [NormedAddCommGroup E] {s σ : ℝ} {d n : ℕ}

def Q (σ : ℝ) (x : E) : ℝ := (Real.pi / Real.log 2) * ‖x‖^2 / σ^2

theorem weight_eq (σ : ℝ) (x : E) : weight σ x = (2:ℝ) ^ (-Q σ x) := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [weight,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Q]
  congr 1
  field_simp

theorem Q_nonneg (σ : ℝ) (x : E) : 0 ≤ Q σ x := by
  unfold Q
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Q_narrow (σ : ℝ) (x : E) : Q (σ/16) x = 256 * Q σ x := by
  unfold Q
  ring

theorem Q_double (σ : ℝ) (x : E) : Q (2*σ) x = Q σ x / 4 := by
  unfold Q
  ring

theorem Q_add (σ : ℝ) (x y : E) : Q σ (x+y) ≤ 2*Q σ x + 2*Q σ y := by
  have h : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
      sq_nonneg (‖x‖-‖y‖)]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold Q
  calc
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.pi/Real.log 2)) (sq_nonneg σ)
    _ = _ := by ring

theorem radius (hσ : 0 < σ) {z f : E} (hz : 8*(d:ℝ) ≤ Q σ z)
    (hf : Q (σ/16) f ≤ 40*d) : ‖f‖ ≤ ‖z‖/5 := by
  rw [Q_narrow] at hf
  have h : 25 * Q σ f ≤ Q σ z := by linarith [Q_nonneg σ f]
  have plog := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Q,Q,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity),
    mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖z‖/5)]
  linarith only [h]

theorem translate {z : E} (hz : Q σ z ≤ 32*d) (f : E) :
    weight (σ/16) f ≤ (2:ℝ)^(64*d) * weight σ (z+f) := by
  rw [weight_eq,weight_eq,← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Q_narrow]
  push_cast
  linarith only [hz,Q_add σ z f,Q_nonneg σ f]

theorem tail {r : ℝ} {f : E} (hf : 40*(d:ℝ) ≤ Q r f) :
    weight r f ≤ weight (2*r) f / (2:ℝ)^(20*d) := by
  rw [le_div_iff₀ (by positivity),weight_eq,weight_eq,← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Q_double]
  push_cast
  linarith only [hf,Q_nonneg r f]

variable (L : AddSubgroup E)

def ball (z : E) : Set L := {x | ‖(x:E)-z‖ ≤ ‖z‖/5}

def prob (σ : ℝ) (A : Set L) :=
  (∑' x : A, weight σ (x.val:E)) / mass (L:Set E) σ

section Geometry
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- One threshold at width s controls each interval below s. -/
theorem half (hσ : 0 < σ) (hle : σ ≤ s) (hg : logRatio L s ≤ 17*d) :
    mass (L:Set E) σ ≤ (2:ℝ)^(17*d) * mass (L:Set E) (σ/2) := by
  have h := (logRatio_mono L hσ hle).trans hg
  have hl := mass_pos (finite_mass L (half_pos hσ))
  rw [logRatio,Real.logb_le_iff_le_rpow (by norm_num) (div_pos
    (mass_pos (finite_mass L hσ)) hl),div_le_iff₀ hl] at h
  rw [← Real.rpow_natCast]
  push_cast
  exact h

theorem chain (hσ : 0 < σ) (hle : σ ≤ s) (hg : logRatio L s ≤ 17*d) (j : ℕ) :
    mass (L:Set E) σ ≤ (2:ℝ)^(17*d*j) * mass (L:Set E) (σ/2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := half L (by positivity : 0 < σ/2^j)
      ((div_le_self hσ.le (one_le_pow₀ (by norm_num))).trans hle) hg
    rw [Nat.mul_succ,pow_add,mul_assoc,pow_succ (2:ℝ) j,← div_div]
    exact ih.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- The mass at σ/16 is paid for by the translated ball and the tail
at twice the smaller width. Closed balls include the boundary case. -/
theorem split_bound (hσ : 0 < σ) (z : L)
    (lo : 8*(d:ℝ) ≤ Q σ (z:E)) (hi : Q σ (z:E) ≤ 32*d) :
    mass (L:Set E) (σ/16) ≤
      (2:ℝ)^(64*d) * (∑' x : ball L z, weight σ (x.val:E)) +
        mass (L:Set E) (2*(σ/16)) / (2:ℝ)^(20*d) := by
  let w := fun x : L => weight σ (x:E)
  let W := (ball L z).indicator w
  let e := Equiv.addLeft z
  have hW : Summable W := by
    have h : Summable w := finite_mass L hσ
    exact h.indicator _
  have shift : Summable (fun f : L => W (e f)) := e.summable_iff.mpr hW
  have sum : (∑' x : ball L z, weight σ (x.val:E)) = ∑' f : L, W (e f) :=
    (tsum_subtype (ball L z) w).trans (e.tsum_eq W).symm
  let v := fun f : L => weight (2*(σ/16)) (f:E)
  have hv : Summable v := finite_mass L (by positivity)
  have hnp (x : L) : 0 ≤ W x := by
    by_cases h : x ∈ ball L z
    · unfold W
      rw [Set.indicator_of_mem h]
      exact (weight_pos ..).le
    · simp only [W, Set.indicator_of_notMem h, le_rfl]
  have each (f : L) :
      weight (σ/16) (f:E) ≤ (2:ℝ)^(64*d) * W (e f) + v f / (2:ℝ)^(20*d) := by
    by_cases h : Q (σ/16) (f:E) ≤ 40*d
    · have inball : e f ∈ ball L z := by
        change ‖((z+f:L):E) - (z:E)‖ ≤ ‖(z:E)‖/5
        rw [AddSubgroup.coe_add, add_sub_cancel_left]
        exact radius hσ lo h
      have weq : W (e f) = weight σ ((z:E) + f) := Set.indicator_of_mem inball w
      rw [weq]
      exact (translate hi _).trans (le_add_of_nonneg_right
        (div_nonneg (weight_pos ..).le (by positivity)))
    · exact (tail (not_le.mp h).le).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hnp _)))
  have sw := shift.mul_left ((2:ℝ)^(64*d))
  have sv := hv.div_const ((2:ℝ)^(20*d))
  rw [sum, ← tsum_mul_left]
  have final : mass (L:Set E) (2*(σ/16)) / (2:ℝ)^(20*d) =
      ∑' f : L, v f / (2:ℝ)^(20*d) := (tsum_div_const ..).symm
  rw [final, ← sw.tsum_add sv]
  exact Summable.tsum_le_tsum each (finite_mass L (by positivity)) (sw.add sv)

theorem half_tail (hσ : 0 < σ) (hle : σ ≤ s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) :
    mass (L:Set E) (2*(σ/16)) / (2:ℝ)^(20*d) ≤ mass (L:Set E) (σ/16) / 2 := by
  have h := half L (by positivity : 0 < 2*(σ/16)) (by linarith : 2*(σ/16) ≤ s) hg
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have pow : (2:ℝ)^(17*d) * 2 ≤ 2^(20*d) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_right_comm,mul_comm _ ((2:ℝ)^(20*d))]
  exact mul_le_mul_of_nonneg_right pow (mass_pos (finite_mass L (by positivity))).le

theorem mass_bound (hσ : 0 < σ) (hle : σ ≤ s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) (z : L) (lo : 8*(d:ℝ) ≤ Q σ (z:E)) (hi : Q σ (z:E) ≤ 32*d) :
    mass (L:Set E) σ ≤ 2 * (2:ℝ)^(132*d) *
      (∑' x : ball L z, weight σ (x.val:E)) := by
  have lo' := split_bound L hσ z lo hi
  have tail' := half_tail L hσ hle hg hd
  have chain' := chain L hσ hle hg 4
  rw [show (2:ℝ)^4 = 16 by norm_num] at chain'
  have narrow : mass (L:Set E) (σ/16) ≤
      2 * ((2:ℝ)^(64*d) * (∑' x : ball L z, weight σ (x.val:E))) := by
    linarith only [lo',tail']
  refine (chain'.trans (mul_le_mul_of_nonneg_left narrow (by positivity))).trans_eq ?_
  rw [show 132*d = 17*d*4 + 64*d by omega,pow_add]
  ring

theorem ideal (hσ : 0 < σ) (hle : σ ≤ s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) (z : L) (lo : 8*(d:ℝ) ≤ Q σ (z:E)) (hi : Q σ (z:E) ≤ 32*d) :
    (1/2:ℝ) * (2:ℝ)^(-((132*d : ℕ):ℝ)) ≤ prob L σ (ball L z) := by
  rw [prob,Real.rpow_neg (by norm_num),Real.rpow_natCast,← div_eq_mul_inv,div_div,
    div_le_div_iff₀ (by positivity) (mass_pos (finite_mass L hσ)),one_mul,mul_comm _ (2 * _)]
  exact mass_bound L hσ hle hg hd z lo hi

end Geometry

/-- Reindex a test by any bijective coefficient system of the lattice.
The numerator and denominator use the same coordinates. -/
theorem prob_reindex {ι : Type*} (e : ι ≃ L) (σ : ℝ) (A : Set L) :
    prob L σ A = (∑' x : {i // e i ∈ A}, weight σ (e x.val:E)) /
      (∑' i, weight σ (e i:E)) := by
  let f : {i // e i ∈ A} ≃ A := e.subtypeEquiv (fun _ => Iff.rfl)
  exact congrArg₂ (· / ·) (f.tsum_eq (fun x : A => weight σ (x.val:E))).symm
    (e.tsum_eq (fun x : L => weight σ (x:E))).symm

theorem kappa_ge : 1 ≤ Real.pi / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith [Real.pi_gt_three,Real.log_two_lt_d9]

/-- The upper shell bound is strong enough to survive the implementation's
length filter. This statement holds for every point of the target ball. -/
theorem length_bound (hσ : 0 < σ) (hn : 132*d ≤ n) {z w : E}
    (hi : Q σ z ≤ 32*d) (hw : ‖w-z‖ ≤ ‖z‖/5) :
    ‖w‖ ≤ 4*n*σ := by
  have bound : 32*d ≤ n^2 := by
    by_cases h : n = 0
    · simp [h] at hn ⊢
      omega
    · exact (show 32*d ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  have d' : 32*(d:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast bound
  have hz : ‖z‖ ≤ n*σ := by
    rw [Q,div_le_iff₀ (sq_pos_of_pos hσ)] at hi
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ n*σ),mul_pow]
    have hsq := mul_le_mul_of_nonneg_right kappa_ge (sq_nonneg ‖z‖)
    linarith only [hsq,hi,mul_le_mul_of_nonneg_right d' (sq_nonneg σ)]
  have h := norm_add_le (w-z) z
  rw [sub_add_cancel] at h
  linarith only [h,hw,hz,norm_nonneg z]

def retained (σ : ℝ) (n : ℕ) (z : E) : Set L :=
  ball L z ∩ {w | ‖(w:E)‖ ≤ 4*n*σ}

theorem retained_eq (hσ : 0 < σ) (hn : 132*d ≤ n) {z : E} (hi : Q σ z ≤ 32*d) :
    retained L σ n z = ball L z :=
  Set.inter_eq_self_of_subset_left (fun _ hw => length_bound hσ hn hi hw)

/-- A single lower probability budget for all useful scales at this d. -/
def success (d : ℕ) : ℝ := (2:ℝ)^(-((132*d : ℕ):ℝ)) / 16

theorem success_pos (d : ℕ) : 0 < success d := by unfold success; positivity

theorem success_le (d : ℕ) : success d ≤ 1 := by
  have le := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num : (1:ℝ) ≤ 2) (neg_nonpos.mpr (Nat.cast_nonneg (132*d)))
  unfold success
  linarith

theorem sampler_loss (hn : 132*d ≤ n) :
    (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤ success d := by
  rw [success,Real.rpow_neg (by norm_num),Real.rpow_neg (by norm_num),
    Real.rpow_natCast,Real.rpow_natCast,← one_div,← one_div,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

section Actual
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem actual (hσ : 0 < σ) (hle : σ ≤ s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) (hn : 132*d ≤ n) (z : L)
    (lo : 8*(d:ℝ) ≤ Q σ (z:E)) (hi : Q σ (z:E) ≤ 32*d)
    {p : ℝ} (sampler : prob L σ (retained L σ n z) / 4 - (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤ p) :
    success d ≤ p := by
  rw [retained_eq L hσ hn hi] at sampler
  have loss := sampler_loss hn
  unfold success at loss ⊢
  linarith only [sampler,loss,ideal L hσ hle hg hd z lo hi]

end Actual
/-- Every nonzero required center reaches a useful dyadic scale before
the stopping threshold. No Gaussian quantity is computed at runtime. -/
theorem exists_scale {K : ℕ} {s r : ℝ} {z : E} (hs : 0 < s)
    (hz : Q s z ≤ 8*d) (gap : r^2 ≤ ‖z‖^2)
    (stop : 8*(d:ℝ) * (s/2^K)^2 ≤ r^2) :
    ∃ i : Fin (K+1), 8*(d:ℝ) ≤ Q (s/2^i.val) z ∧ Q (s/2^i.val) z ≤ 32*d := by
  have last : 8*(d:ℝ) ≤ Q (s/2^K) z := by
    rw [Q,le_div_iff₀ (by positivity)]
    exact (stop.trans gap).trans (le_mul_of_one_le_left (sq_nonneg _) kappa_ge)
  classical
  have sat : ∃ i : ℕ, 8*(d:ℝ) ≤ Q (s/2^i) z := ⟨K,last⟩
  refine ⟨⟨Nat.find sat,Nat.lt_succ_of_le (Nat.find_le last)⟩, Nat.find_spec sat, ?_⟩
  change Q (s/2^Nat.find sat) z ≤ 32*d
  cases eq : Nat.find sat with
  | zero =>
    rw [pow_zero,div_one]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  | succ j =>
    have small := Nat.find_min sat (show j < Nat.find sat by omega)
    have e : Q (s/2^(j+1)) z = 4 * Q (s/2^j) z := by
      rw [pow_succ,Q,Q]
      ring
    rw [e]
    linarith only [not_le.mp small]

/-- The 136d sample budget compensates for the factor 16 completely,
including at d = 1. -/
theorem trial_budget (hd : 1 ≤ d) : 1 ≤ (2:ℝ)^(136*d) * success d := by
  rw [success,Real.rpow_neg (by norm_num),Real.rpow_natCast,← mul_div_assoc,
    ← div_eq_mul_inv,div_div,one_le_div (by positivity),
    show (16:ℝ) = 2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def centers (s : ℝ) (d : ℕ) : Set L := {z | Q s (z:E) ≤ 8*d}

theorem center_weight {z : L} (hz : z ∈ centers L s d) :
    (2:ℝ)^(-((8*d:ℕ):ℝ)) ≤ weight s (z:E) := by
  rw [weight_eq]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  exact neg_le_neg hz

section Centers
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem centers_finite (hs : 0 < s) (d : ℕ) : (centers L s d).Finite := by
  have sum : Summable (fun z : L => weight s (z:E)) := finite_mass L hs
  have small := sum.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by positivity : 0 < (2:ℝ)^(-((8*d:ℕ):ℝ))))
  exact (Filter.mem_cofinite.mp small).subset (fun z hz h => not_le.mpr h (center_weight L hz))

theorem centers_card (hs : 0 < s) (d : ℕ) :
    ((centers L s d).ncard:ℝ) ≤ (2:ℝ)^(8*d) * mass (L:Set E) s := by
  have fin := centers_finite L hs d
  have sum : Summable (fun z : L => weight s (z:E)) := finite_mass L hs
  have hl := Finset.sum_le_sum (s := fin.toFinset)
    (fun z hz => center_weight L (fin.mem_toFinset.mp hz))
  have h := hl.trans (sum.sum_le_tsum fin.toFinset (fun _ _ => (weight_pos ..).le))
  rw [Finset.sum_const,nsmul_eq_mul,Real.rpow_neg (by norm_num),Real.rpow_natCast,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  rw [Set.ncard_eq_toFinset_card _ fin,mul_comm]
  exact h

/-- An explicit packing estimate by residue digits. If K halvings
reach the stopping scale, reducing all coordinates modulo 2^(K+2)
is injective on the required centers. -/
theorem centers_bound {K : ℕ} {r : ℝ} (hs : 0 < s) (hd : 1 ≤ d)
    (stop : 8*(d:ℝ) * (s/2^K)^2 ≤ r^2)
    (gap : ∀ z : L, (z:E) ≠ 0 → r^2 ≤ ‖(z:E)‖^2) :
    (centers L s d).ncard ≤ 2^((K+2)*ParityMass.Discrete.rank L) := by
  let m := 2^(K+2)
  have mg : 32 * (d:ℝ) * s^2 < (m:ℝ)^2 * r^2 := by
    have h : (0:ℝ) < d := by exact_mod_cast hd
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at stop
    have eq : (m:ℝ)^2 * r^2 = 16 * (r^2 * ((2:ℝ)^K)^2) := by
      unfold m
      push_cast
      rw [pow_add]
      ring
    rw [eq]
    linarith only [stop,mul_pos h (sq_pos_of_pos hs)]
  have close (z : centers L s d) : ‖(z.val:E)‖^2 ≤ 8*d*s^2 := by
    have h : Q s (z.val:E) ≤ 8*d := z.property
    rw [Q,div_le_iff₀ (sq_pos_of_pos hs)] at h
    exact (le_mul_of_one_le_left (sq_nonneg _) kappa_ge).trans h
  let e := (Equiv.ofBijective _ (ParityMass.digits_representatives
    (coords L) (by positivity : 0 < m))).symm
  let code := fun x : centers L s d => (e x.val).1
  have repr (x : L) : ParityMass.digits (coords L) m (e x).1 + m • (e x).2 = x :=
    e.symm_apply_apply x
  have inj : Function.Injective code := by
    intro x y he
    change (e x.val).1 = (e y.val).1 at he
    let v : L := (e x.val).2 - (e y.val).2
    have diff : x.val-y.val = m • v := by
      have hx := repr x.val
      rw [he] at hx
      exact (congrArg₂ (· - ·) hx.symm (repr y.val).symm).trans
        (by rw [add_sub_add_left_eq_sub,← smul_sub])
    by_cases eq : (v:E) = 0
    · have zero : v = 0 := Subtype.ext eq
      rw [zero,smul_zero] at diff
      exact Subtype.ext (sub_eq_zero.mp diff)
    have far := mg.trans_le (mul_le_mul_of_nonneg_left (gap v eq) (sq_nonneg _))
    have dx : (x.val:E)-(y.val:E) = (m:ℝ) • (v:E) := by
      rw [Nat.cast_smul_eq_nsmul,← AddSubgroup.coe_sub,diff,AddSubgroup.coe_nsmul]
    have dn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x.val:E) (y.val:E)) 2
    rw [dx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg m),mul_pow] at dn
    exfalso
    linarith only [far,dn,sq_nonneg (‖(x.val:E)‖-‖(y.val:E)‖),close x,close y]
  let _ := (centers_finite L hs d).fintype
  have le := Fintype.card_le_of_injective code inj
  rw [Set.fintypeCard_eq_ncard,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at le
  rw [pow_mul]
  exact le

end Centers

section Probability
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T k : ℕ}

theorem miss_bound {X : Fin T → Ω → α} {A : Set α}
    (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hd : 1 ≤ d) (hT : 2^(136*d) * k ≤ T)
    (probability : ∀ i, success d ≤ (μ (X i ⁻¹' A)).toReal) :
    μ {ω | ∀ i, X i ω ∉ A} ≤ ENNReal.ofReal (Real.exp (-(k:ℝ))) := by
  have pos := (success_pos d).le
  have b := CVP.SampleWitness.misses hind hmeas Finset.univ A (ENNReal.ofReal (success d))
    (fun i _ => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (probability i))
  simp only [Finset.mem_univ,forall_const,Finset.card_univ,Fintype.card_fin] at b
  apply b.trans
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ pos,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (success_le d))]
  apply ENNReal.ofReal_le_ofReal
  have step : 1 - success d ≤ Real.exp (-(success d)) := by
    linarith only [Real.add_one_le_exp (-(success d))]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (success_le d)) step T).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have t : (2:ℝ)^(136*d) * k ≤ T := by exact_mod_cast hT
  linarith only [mul_le_mul_of_nonneg_right t pos,
    mul_le_mul_of_nonneg_right (trial_budget hd) (Nat.cast_nonneg k)]

variable {K : ℕ}

/-- The observation may reject an output. Rejected draws remain in the
probability space and cannot become successes of any event. -/
def observe (read : α → Option L) (A : Set L) : Set α :=
  {a | ∃ x ∈ A, read a = some x}

/-- A total of K+1 rows of T draws, adjoining zero and retaining all
decoded vectors below their own row's length cutoff. -/
def pool (s : ℝ) (n : ℕ) (read : α → Option L)
    (X : Fin (K+1) → Fin T → Ω → α) (ω : Ω) : Set E :=
  insert 0 {v | ∃ (i : Fin (K+1)) (j : Fin T) (x : L), read (X i j ω) = some x ∧
    ‖(x:E)‖ ≤ 4*n*(s/2^i.val) ∧ (x:E) = v}

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- For every nonzero center at least one row gives the claimed miss
bound. The row is chosen from deterministic geometry before any draws. -/
theorem center_miss (hs : 0 < s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) (hn : 132*d ≤ n) (hT : 2^(136*d) * k ≤ T)
    {r : ℝ} (stop : 8*(d:ℝ) * (s/2^K)^2 ≤ r^2)
    (read : α → Option L) (X : Fin (K+1) → Fin T → Ω → α)
    (ind : ∀ i, iIndepFun (X i) μ) (meas : ∀ i j, Measurable (X i j))
    (sampler : ∀ i j (A : Set L),
      prob L (s/2^i.val) A / 4 - (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤
        (μ (X i j ⁻¹' observe L read A)).toReal)
    (z : L) (hz : z ∈ centers L s d) (gap : r^2 ≤ ‖(z:E)‖^2) :
    μ {ω | ¬ ∃ a ∈ pool L s n read X ω, ‖(z:E)-a‖ ≤ ‖(z:E)‖/5} ≤
      ENNReal.ofReal (Real.exp (-(k:ℝ))) := by
  obtain ⟨i,lo,hi⟩ := exists_scale hs (show Q s (z:E) ≤ 8*d from hz) gap stop
  let A := retained L (s/2^i.val) n z
  have hσ : 0 < s/2^i.val := by positivity
  have hle : s/2^i.val ≤ s := div_le_self hs.le (one_le_pow₀ (by norm_num))
  have lb (j : Fin T) : success d ≤ (μ (X i j ⁻¹' observe L read A)).toReal :=
    actual L hσ hle hg hd hn z lo hi (sampler i j A)
  refine le_trans (measure_mono ?_) (miss_bound (ind i) (meas i) hd hT lb)
  intro ω fail j hit
  obtain ⟨x, ⟨near, kept⟩, hx⟩ := hit
  apply fail
  exact ⟨(x:E), Or.inr ⟨i,j,x,hx,kept,rfl⟩, by rw [norm_sub_rev]; exact near⟩

/-- Simultaneous coverage of the entire ball by the same pooled table.
Rows need not be independent of each other. -/
theorem coverage_failure (hs : 0 < s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) (hn : 132*d ≤ n) (hT : 2^(136*d) * k ≤ T)
    {r : ℝ} (stop : 8*(d:ℝ) * (s/2^K)^2 ≤ r^2)
    (gap : ∀ z : L, (z:E) ≠ 0 → r^2 ≤ ‖(z:E)‖^2)
    (read : α → Option L) (X : Fin (K+1) → Fin T → Ω → α)
    (ind : ∀ i, iIndepFun (X i) μ) (meas : ∀ i j, Measurable (X i j))
    (sampler : ∀ i j (A : Set L),
      prob L (s/2^i.val) A / 4 - (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤
        (μ (X i j ⁻¹' observe L read A)).toReal) :
    μ {ω | ¬ ∀ z ∈ L, Q s z ≤ 8*d →
      ∃ a ∈ pool L s n read X ω, ‖z-a‖ ≤ ‖z‖/5} ≤
      ((centers L s d).ncard : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(k:ℝ))) := by
  have fin := centers_finite L hs d
  let bad (z : L) := {ω | ¬ ∃ a ∈ pool L s n read X ω, ‖(z:E)-a‖ ≤ ‖(z:E)‖/5}
  have each (z : L) (hz : z ∈ fin.toFinset) :
      μ (bad z) ≤ ENNReal.ofReal (Real.exp (-(k:ℝ))) := by
    by_cases h0 : (z:E) = 0
    · have empty : bad z = ∅ := by
        ext ω
        simp [bad,h0,pool]
      simp [empty]
    exact center_miss L hs hg hd hn hT stop read X ind meas sampler z
      (fin.mem_toFinset.mp hz) (gap z h0)
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le fin.toFinset bad).trans
    ((Finset.sum_le_sum each).trans_eq ?_))
  · intro ω hω
    by_contra missing
    apply hω
    intro z hz short
    by_contra absent
    exact missing (Set.mem_iUnion₂.mpr
      ⟨⟨z,hz⟩,fin.mem_toFinset.mpr short,absent⟩)
  · rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ fin]

/-- Absorb a finite union over at most 2^m events into m extra units
of independent repetition. -/
theorem union_exp {N m : ℕ} (hN : N ≤ 2^m) (t : ℕ) :
    (N:ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((m+t:ℕ):ℝ))) ≤
      ENNReal.ofReal (Real.exp (-(t:ℝ))) := by
  have h : (N:ℝ) ≤ Real.exp (m:ℝ) := by
    have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have p := pow_le_pow_left₀ (by norm_num) h₂ m
    rw [← Real.exp_nat_mul,mul_one] at p
    exact le_trans (by exact_mod_cast hN) p
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,Nat.cast_add]
  congr 1
  ring

/-- Explicit simultaneous failure probability, with no packing-number
assumption. The same k and K are used for every target in the row. -/
theorem amplified (hs : 0 < s) (hg : logRatio L s ≤ 17*d)
    (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hT : 2^(136*d) * ((K+2)*ParityMass.Discrete.rank L + k) ≤ T)
    {r : ℝ} (stop : 8*(d:ℝ) * (s/2^K)^2 ≤ r^2)
    (gap : ∀ z : L, (z:E) ≠ 0 → r^2 ≤ ‖(z:E)‖^2)
    (read : α → Option L) (X : Fin (K+1) → Fin T → Ω → α)
    (ind : ∀ i, iIndepFun (X i) μ) (meas : ∀ i j, Measurable (X i j))
    (sampler : ∀ i j (A : Set L),
      prob L (s/2^i.val) A / 4 - (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤
        (μ (X i j ⁻¹' observe L read A)).toReal) :
    μ {ω | ¬ ∀ z ∈ L, Q s z ≤ 8*d →
      ∃ a ∈ pool L s n read X ω, ‖z-a‖ ≤ ‖z‖/5} ≤
      ENNReal.ofReal (Real.exp (-(k:ℝ))) :=
  (coverage_failure L hs hg hd hn hT stop gap read X ind meas sampler).trans
    (union_exp (centers_bound L hs hd stop gap) k)

/-- A single move table can include samples from any additional widths.
Only indices in G need the admissibility and sampling conditions. Grids
may use different stopping indices and different numbers of draws.
There is no independence requirement between rows or between widths. -/
theorem grid_failure {ι : Type*} (G : Finset ι) {ℓ : ℕ} (size : G.card ≤ 2^ℓ)
    (width : ι → ℝ) (depth draws : ι → ℕ) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hs : ∀ i ∈ G, 0 < width i) (hg : ∀ i ∈ G, logRatio L (width i) ≤ 17*d)
    (hT : ∀ i ∈ G, 2^(136*d) * ((depth i+2)*ParityMass.Discrete.rank L + (ℓ+k)) ≤ draws i)
    {r : ℝ} (stop : ∀ i ∈ G, 8*(d:ℝ) * (width i/2^(depth i))^2 ≤ r^2)
    (gap : ∀ z : L, (z:E) ≠ 0 → r^2 ≤ ‖(z:E)‖^2)
    (read : ι → α → Option L) (X : ∀ i, Fin (depth i+1) → Fin (draws i) → Ω → α)
    (ind : ∀ i ∈ G, ∀ j, iIndepFun (X i j) μ)
    (meas : ∀ i ∈ G, ∀ j t, Measurable (X i j t))
    (sampler : ∀ i ∈ G, ∀ j t (A : Set L),
      prob L (width i/2^j.val) A / 4 - (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤
        (μ (X i j t ⁻¹' observe L (read i) A)).toReal)
    (bank : Ω → Set E)
    (kept : ∀ ω, ∀ i ∈ G, pool L (width i) n (read i) (X i) ω ⊆ bank ω) :
    μ {ω | ¬ ∀ i ∈ G, ∀ z ∈ L, Q (width i) z ≤ 8*d →
      ∃ a ∈ bank ω, ‖z-a‖ ≤ ‖z‖/5} ≤ ENNReal.ofReal (Real.exp (-(k:ℝ))) := by
  let bad := fun i => {ω | ¬ ∀ z ∈ L, Q (width i) z ≤ 8*d →
    ∃ a ∈ pool L (width i) n (read i) (X i) ω, ‖z-a‖ ≤ ‖z‖/5}
  have each (i) (hi : i ∈ G) :
      μ (bad i) ≤ ENNReal.ofReal (Real.exp (-((ℓ+k : ℕ):ℝ))) :=
    amplified L (hs i hi) (hg i hi) hd hn (hT i hi) (stop i hi) gap
      (read i) (X i) (ind i hi) (meas i hi) (sampler i hi)
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le G bad).trans
    ((Finset.sum_le_sum each).trans ?_))
  · intro ω fail
    by_contra missed
    apply fail
    intro i hi z hz short
    have ok : ω ∉ bad i := fun h => missed (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
    obtain ⟨a,ha,close⟩ := (not_not.mp ok) z hz short
    exact ⟨a,kept ω i hi ha,close⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact union_exp size k

end Probability
end CVP.NetMass
