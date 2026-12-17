module

public import CVP.RankGap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian mass on parity classes

The squared-distance offset belongs to the surrounding translate. It
stays fixed when passing to a parity class. The square of a class mass
is reindexed by half-difference and half-sum in the original lattice.
The bound for one class does not require a finite-index hypothesis.
-/

@[expose] public section
noncomputable section

namespace CVP.ParityMass

open CVP.RankGap
open scoped InnerProductSpace

section Reindex
variable {G : Type*} [AddCommGroup G]

/-- The two positions in a translated parity class are indexed by `k`
and `k-f`. The inverse recovers the half-difference `f` and the position
of the midpoint in the translated class. -/
def pairEquiv (G : Type*) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.2, p.2 - p.1)
  invFun p := (p.1 - p.2, p.1)
  left_inv := by rintro ⟨u, v⟩; simp
  right_inv := by rintro ⟨u, v⟩; simp

/-- The iterated series and every row are summable. The identity is an
actual equivalence of ordered pairs, including the diagonal. -/
theorem square_rows {f : G → ℝ} (hs : Summable f) (hn : ∀ k, 0 ≤ f k) :
    (∀ u, Summable fun k => f k * f (k-u)) ∧
    Summable (fun u => ∑' k, f k * f (k-u)) ∧
    (∑' k, f k)^2 = ∑' u, ∑' k, f k * f (k-u) := by
  have prod := hs.mul_of_nonneg hs hn hn
  have hp := (pairEquiv G).summable_iff.mpr prod
  refine ⟨fun u => hp.prod_factor u, hp.prod, ?_⟩
  rw [sq, hs.tsum_mul_tsum hs prod, ← (pairEquiv G).tsum_eq]
  exact hp.tsum_prod

/-- A transversal and unique coordinates along the subgroup of multiples.
This formulation permits either a quotient or explicit finite digits. -/
def Representatives {ι : Type*} (d : ℕ) (rep : ι → G) : Prop :=
  Function.Bijective (fun z : ι × G => rep z.1 + d • z.2)

theorem partition {ι : Type*} [Fintype ι] {d : ℕ} {rep : ι → G}
    (hr : Representatives d rep) {f : G → ℝ} (hf : Summable f) :
    ∑' k, f k = ∑ i, ∑' k, f (rep i + d • k) := by
  let e := Equiv.ofBijective _ hr
  have h := e.summable_iff.mpr hf
  exact (e.tsum_eq f).symm.trans (h.tsum_prod.trans (tsum_fintype _))

end Reindex

section Maximal

/-- A uniform bound from a square estimate. A maximum need not be
attained. This applies to a family indexed by all lattice points. -/
theorem bounded_of_square {ι : Type*} [Nonempty ι] {F : ι → ℝ} {W : ℝ}
    (hn : ∀ i, 0 ≤ F i) (hb : BddAbove (Set.range F)) (hw : 0 ≤ W)
    (hsq : ∀ i, F i ^ 2 ≤ W * (⨆ j, F j)) (i : ι) : F i ≤ W := by
  let M := ⨆ j, F j
  have hM : 0 ≤ M := (hn i).trans (le_ciSup hb i)
  have h : M ≤ Real.sqrt (W * M) := ciSup_le fun j => Real.le_sqrt_of_sq_le (hsq j)
  have upper := pow_le_pow_left₀ hM h 2
  rw [Real.sq_sqrt (mul_nonneg hw hM)] at upper
  exact (le_ciSup hb i).trans (show M ≤ W by nlinarith)

end Maximal

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E} {x : E} {D s : ℝ}

/-- Weight normalized by a common squared-distance offset. -/
def energy (D s : ℝ) (x : E) : ℝ := Real.exp (-Real.pi * (‖x‖^2 - D) / s^2)

def relative (K : AddSubgroup E) (x : E) (D s : ℝ) : ℝ :=
  ∑' k : K, energy D s (x + k)

theorem energy_pos (D s : ℝ) (x : E) : 0 < energy D s x := Real.exp_pos _

@[simp] theorem energy_zero (s : ℝ) (x : E) : energy 0 s x = weight s x := by
  simp [energy, weight]

theorem energy_scale (D s : ℝ) (x : E) :
    energy D s x = Real.exp (Real.pi * D / s^2) * weight s x := by
  rw [energy, weight, ← Real.exp_add]
  congr 1
  ring

theorem summable_energy {ι : Type*} {f : ι → E}
    (hf : Summable fun i => weight s (f i)) (D : ℝ) :
    Summable fun i => energy D s (f i) := by
  simp_rw [energy_scale]
  exact hf.mul_left _

theorem energy_le_one (hD : D ≤ ‖x‖^2) (s : ℝ) : energy D s x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sub_nonneg.mpr hD))
    (sq_nonneg _)

theorem split_energy (D s : ℝ) (x : E) :
    energy D s x = energy D (Real.sqrt 2 * s) x ^ 2 := by
  rw [sq (energy ..), energy, energy, ← Real.exp_add, mul_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  ring

theorem energy_le_wide (hD : D ≤ ‖x‖^2) (s : ℝ) :
    energy D s x ≤ energy D (Real.sqrt 2 * s) x := by
  rw [split_energy D s, sq]
  exact mul_le_of_le_one_right (energy_pos ..).le (energy_le_one hD _)

variable [InnerProductSpace ℝ E]

/-- A single class `x + 2K`, with one term per lattice point. -/
def bucket (K : AddSubgroup E) (x : E) (D s : ℝ) : ℝ :=
  ∑' k : K, energy D s (x + (2 : ℝ) • (k : E))

theorem class_injective (K : AddSubgroup E) (i : K) :
    Function.Injective (fun k : K => i + (2 : ℕ) • k) := by
  intro k l he
  have eq := congrArg (fun q : K => (q : E)) (add_left_cancel he)
  apply Subtype.ext
  apply smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
  simpa only [AddSubgroup.coe_add, two_nsmul, two_smul] using eq

theorem bucket_summable (hf : Summable fun k : K => energy D s (x + k)) (i : K) :
    Summable fun k : K => energy D s (x + i + (2 : ℝ) • (k : E)) := by
  have h := hf.comp_injective (class_injective K i)
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, AddSubgroup.coe_add, two_smul, add_assoc]

theorem bucket_le_total (hf : Summable fun k : K => energy D s (x + k)) (i : K) :
    bucket K (x+i) D s ≤ relative K x D s := by
  refine Summable.tsum_le_tsum_of_inj _ (class_injective K i)
    (fun _ _ => (energy_pos ..).le) ?_ (bucket_summable hf i) hf
  intro k
  simp only [AddSubgroup.coe_add, two_smul, add_assoc]
  exact le_rfl

/-- The normalization cancels once, leaving an ordinary centered weight
on the half-difference. -/
theorem parallelogram (D s : ℝ) (z f : E) :
    energy D (Real.sqrt 2 * s) (z+f) * energy D (Real.sqrt 2 * s) (z-f) =
      weight s f * energy D s z := by
  rw [energy, energy, weight, energy, ← Real.exp_add, ← Real.exp_add, mul_pow,
    Real.sq_sqrt (by norm_num), ← add_div, ← mul_add]
  have he : ‖z+f‖^2 - D + (‖z-f‖^2 - D) = 2*(‖z‖^2 + ‖f‖^2 - D) := by
    linarith only [parallelogram_law_with_norm ℝ z f]
  rw [he]
  congr 1
  ring

/-- Square identity on one parity class. Only the summability of that
class at the larger width is used. -/
theorem bucket_square (hf : Summable fun k : K =>
    energy D (Real.sqrt 2 * s) (x + (2 : ℝ) • (k : E))) :
    bucket K x D (Real.sqrt 2 * s) ^ 2 =
      ∑' f : K, weight s (f : E) * bucket K (x - f) D s := by
  obtain ⟨_, _, eq⟩ := square_rows hf (fun _ => (energy_pos ..).le)
  unfold bucket
  rw [eq]
  refine tsum_congr fun f => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h₁ : x + (2 : ℝ) • (k : E) = (x - f + (2 : ℝ) • (k : E)) + f := by abel
  have h₂ : x + (2 : ℝ) • ((k-f : K) : E) = (x - f + (2 : ℝ) • (k : E)) - f := by
    rw [AddSubgroup.coe_sub, smul_sub, two_smul, two_smul]
    abel
  exact (congrArg₂ (· * ·) (congrArg (energy _ _) h₁)
    (congrArg (energy _ _) h₂)).trans (parallelogram ..)

end CVP.ParityMass
