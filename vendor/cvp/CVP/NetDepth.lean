module

public import CVP.RelativeNet
public import CVP.NetMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer correction and move-net depths for rational CVP

The subroutines need only the bit lengths of d, the numerator of the
squared width, and a common denominator of the input basis. The same
upper bound pays for both the correction budget and the number of rows.
-/

@[expose] public section
namespace CVP.NetDepth
open CVPBase.Distance CVP.FixedMoves

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (d : ℕ) (q : ℚ)

/-- Number of corrective moves. One more pass tests stationarity. -/
def steps : ℕ := 3 + d.size + q.num.natAbs.size + 2*(denominator B 0).size

/-- Number of halvings of the width. The initial width is row zero. -/
def halves : ℕ := (steps B d q + 1) / 2

/-- A positive rational separation bound in the original lattice. -/
def separation : ℚ := 1 / (denominator B 0 : ℚ)

theorem separation_pos : 0 < separation B := by
  unfold separation
  have := denominator_pos B 0
  positivity

theorem separation_sq : (separation B : ℝ)^2 = 1 / (denominator B 0 : ℝ)^2 := by
  rw [separation,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_div_pow]

theorem gap {v : Ambient m} (hv : v ∈ lattice B) (hne : v ≠ 0) :
    (separation B : ℝ)^2 ≤ ‖v‖^2 := by
  rw [separation_sq]
  exact lattice_gap B hv hne

/-- A linear bound in the total denominator lengths. -/
theorem steps_width :
    steps B d q ≤ 3 + d.size + q.num.natAbs.size +
      2 * (1 + ∑ i, (2 + ∑ j, (B i j).den.size)) := by
  have h := denominator_size B 0
  simp only [Pi.zero_apply, Rat.den_zero, Nat.size_one, ← Nat.add_assoc,
    show 1+1 = (2:ℕ) from rfl] at h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _

/-- If every denominator has at most b bits, both loop lengths are
bounded by the same explicit polynomial in the raw input widths. -/
theorem lengths {b : ℕ} (width : ∀ i j, (B i j).den.size ≤ b) :
    let P := 4 + d.size + q.num.natAbs.size + 2*(1 + m*(2+n*b))
    steps B d q + 1 ≤ P ∧ halves B d q + 1 ≤ P := by
  have row (i : Fin m) : (∑ j, (B i j).den.size) ≤ n*b := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => b)
      (fun j _ => width i j)
  have all : (∑ i, (2 + ∑ j, (B i j).den.size)) ≤ m*(2+n*b) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 2+n*b)
      (fun i _ => Nat.add_le_add_left (row i) 2)
  have h := steps_width B d q
  dsimp only [halves]
  omega

theorem num_bound (hq : 0 ≤ q) : (q:ℝ) < 2^q.num.natAbs.size := by
  have hn := Rat.num_nonneg.mpr hq
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  rw [Rat.cast_def]
  refine (div_le_self (by exact_mod_cast hn) hd).trans_lt ?_
  have eq : (q.num:ℝ) = q.num.natAbs := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
  rw [eq]
  exact_mod_cast Nat.lt_size_self _

theorem threshold (hq : 0 ≤ q) :
    8*(d:ℝ)*q*(denominator B 0 : ℝ)^2 < 2^steps B d q := by
  let D := denominator B 0
  have hd : (d:ℝ) ≤ 2^d.size := by exact_mod_cast (Nat.lt_size_self d).le
  have hD : (D:ℝ) ≤ 2^D.size := by exact_mod_cast (Nat.lt_size_self D).le
  have qp : (0:ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ 8 * (2:ℝ)^d.size * q * (2^D.size)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by norm_num)) qp)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _) (sq_nonneg _) (by positivity)
    _ < 8 * (2:ℝ)^d.size * 2^q.num.natAbs.size * (2^D.size)^2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (num_bound q hq) (by positivity))
        (by positivity)
    _ = _ := by
      unfold steps D
      rw [pow_add, pow_add, pow_add, Nat.mul_comm 2 (denominator B 0).size, pow_mul]
      norm_num

theorem correction_cap (hq : 0 ≤ q) :
    (7/25:ℝ)^steps B d q * (8*d*(q:ℝ)) < (separation B : ℝ)^2 := by
  have qp : (0:ℝ) ≤ q := by exact_mod_cast hq
  have dp : (0:ℝ) < denominator B 0 := by exact_mod_cast denominator_pos B 0
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/25)
      (by norm_num : (7/25:ℝ) ≤ 1/2) _) (by positivity)) ?_
  rw [one_div_pow, separation_sq, div_mul_eq_mul_div, one_mul,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact threshold B d q hq

theorem row_cap (hq : 0 ≤ q) :
    8*(d:ℝ)*q / 4^halves B d q ≤ (separation B : ℝ)^2 := by
  rw [separation_sq,div_le_div_iff₀ (by positivity)
    (sq_pos_of_pos (by exact_mod_cast denominator_pos B 0)),one_mul]
  refine (threshold B d q hq).le.trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold halves; omega)

theorem stopping_scale (hq : 0 ≤ q) :
    8*(d:ℝ) * (Real.sqrt (q:ℝ) / 2^halves B d q)^2 ≤ (separation B : ℝ)^2 := by
  rw [div_pow, Real.sq_sqrt (by exact_mod_cast hq), ← mul_div_assoc,
    ← pow_mul, Nat.mul_comm _ 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  exact row_cap B d q hq

open CVP.NetMass CVP.NearTable CVP.Candidates CVP.MoveGeometry

/-- Deterministic coverage in the actual list of integer moves. -/
noncomputable def Covered (us : List (Fin n → ℤ)) : Prop :=
  ∀ v ∈ lattice B, Q (Real.sqrt (q:ℝ)) v ≤ 8*d →
    ∃ u ∈ 0 :: us, ‖v - point B u‖ ≤ ‖v‖/5

/-- The correction and filtering caller now needs only the energy
conditions and the two mathematical events. There is no pass-count premise. -/
theorem sandwich {t : Fin m → ℚ} {us roots : List (Fin n → ℤ)} {δ : ℚ}
    (hB : LinearIndependent ℚ B.col) (hq : 0 < q)
    (net : Covered B d q us)
    (hits : ∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) →
      ∃ u, a + 2 • u ∈ roots ∧ Q (Real.sqrt (q:ℝ)) (point B u) ≤ 19*d/3)
    (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ)) :
    let S := output B t us roots (steps B d q + 1) δ
    (S.map parity).Nodup ∧ (∃ a ∈ S, Closest B t a) ∧
    (∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) → a ∈ S) ∧
    (∀ a ∈ S, Near B t δ a ∧ Cell (lattice B) 3 (residual B t a)) := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have hs := Real.sqrt_pos.mpr qp
  refine RelativeNet.v03_sandwich hB hs (Nat.cast_nonneg d) kappa_ge net hits hδ ?_ ?_
  · rw [Real.sq_sqrt qp.le, div_le_iff₀ qp]
    exact tol
  · rw [Real.sq_sqrt qp.le, ← separation_sq]
    exact correction_cap B d q hq.le

section Probability
open MeasureTheory ProbabilityTheory GaussianMass
variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform coverage at all admissible grid widths. The gap and all
stopping rows are determined by B, d and the rational squared widths. -/
theorem grid_failure (L : AddSubgroup (Ambient m)) [DiscreteTopology L]
    (hL : (L : Set (Ambient m)) = lattice B)
    (G : Finset ι) {ℓ k : ℕ} (size : G.card ≤ 2^ℓ)
    (width : ι → ℚ) (draws : ι → ℕ) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hs : ∀ i ∈ G, 0 < width i)
    (hg : ∀ i ∈ G, logRatio L (Real.sqrt (width i:ℝ)) ≤ 17*d)
    (hT : ∀ i ∈ G, 2^(136*d) * ((halves B d (width i)+2)*ParityMass.Discrete.rank L +
      (ℓ+k)) ≤ draws i)
    (read : ι → α → Option L)
    (X : ∀ i, Fin (halves B d (width i)+1) → Fin (draws i) → Ω → α)
    (ind : ∀ i ∈ G, ∀ j, iIndepFun (X i j) μ)
    (meas : ∀ i ∈ G, ∀ j t, Measurable (X i j t))
    (sampler : ∀ i ∈ G, ∀ j t (A : Set L),
      prob L (Real.sqrt (width i:ℝ)/2^j.val) A / 4 - (2:ℝ)^(-((n+8:ℕ):ℝ)) ≤
        (μ (X i j t ⁻¹' observe L (read i) A)).toReal)
    (us : Ω → List (Fin n → ℤ))
    (kept : ∀ ω, ∀ i ∈ G, pool L (Real.sqrt (width i:ℝ)) n (read i) (X i) ω ⊆ vectors B (us ω)) :
    μ {ω | ¬ ∀ i ∈ G, Covered B d (width i) (us ω)} ≤
      ENNReal.ofReal (Real.exp (-(k:ℝ))) := by
  have hgap (z : L) (hne : (z : Ambient m) ≠ 0) :
      (separation B : ℝ)^2 ≤ ‖(z : Ambient m)‖^2 :=
    gap B (by rw [← hL]; exact z.property) hne
  have ans := NetMass.grid_failure L G size (fun i => Real.sqrt (width i:ℝ))
    (fun i => halves B d (width i)) draws hd hn
    (fun i hi => Real.sqrt_pos.mpr (by exact_mod_cast hs i hi)) hg hT
    (fun i hi => stopping_scale B d _ (hs i hi).le) hgap read X ind meas sampler
    (fun ω => vectors B (us ω)) kept
  refine (measure_mono ?_).trans ans
  intro ω fail ok
  apply fail
  intro i hi v hv small
  have mem : v ∈ (L:Set (Ambient m)) := by rw [hL]; exact hv
  obtain ⟨_, ⟨u,hu,rfl⟩,close⟩ := ok i hi v mem small
  exact ⟨u,hu,close⟩

end Probability
end CVP.NetDepth
