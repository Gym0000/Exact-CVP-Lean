module

public import CVP.ParityMassBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residue digits and total normalized mass

For a free lattice with `n` integer coordinates the digit vectors give
exactly `d^n` representatives modulo `d`. This includes the empty basis.
The number of parity classes then bounds the normalized mass of a
translate. All sums use the common squared-distance offset of the translate.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityMass

open CVP.RankGap

section Digits
variable {G : Type*} [AddCommGroup G] {n d : ℕ}

/-- Coefficients in the half-open interval from 0 to `d`. -/
def digits (b : G ≃+ (Fin n → ℤ)) (d : ℕ) (i : Fin n → Fin d) : G :=
  b.symm (fun j => (i j : ℤ))

theorem digits_representatives (b : G ≃+ (Fin n → ℤ)) (hd : 0 < d) :
    Representatives d (digits b d) := by
  have hpos : (0:ℤ) < d := by exact_mod_cast hd
  have eval (i : Fin n → Fin d) (k : G) (j : Fin n) :
      b (digits b d i + d • k) j = (i j : ℤ) + d * b k j := by
    rw [map_add, map_nsmul, digits, b.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul]
  constructor
  · rintro ⟨i,k⟩ ⟨i',k'⟩ he
    have eq (j : Fin n) : (i j : ℤ) + d * b k j = (i' j : ℤ) + d * b k' j := by
      rw [← eval, ← eval]
      exact congrFun (congrArg b he) j
    have same : i = i' := by
      funext j
      have e := congrArg (fun z : ℤ => z % d) (eq j)
      rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
      exact Fin.ext (by omega)
    subst i'
    exact Prod.ext rfl (b.injective (funext fun j =>
      mul_left_cancel₀ hpos.ne' (add_left_cancel (eq j))))
  · intro x
    let i : Fin n → Fin d := fun j =>
      ⟨(b x j % d).toNat, by have := Int.emod_lt_of_pos (b x j) hpos; omega⟩
    let k := b.symm (fun j => b x j / d)
    refine ⟨(i,k), b.injective ?_⟩
    funext j
    change b (digits b d i + d • k) j = b x j
    rw [eval]
    dsimp only [i, k]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), b.apply_symm_apply,
      Int.emod_add_mul_ediv]

end Digits

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E} {x : E} {D s : ℝ}
  {ι : Type*} [Fintype ι] {rep : ι → K} {n : ℕ}

/-- Normalized mass of a translate, divided by the centered mass. -/
def normalized (K : AddSubgroup E) (x : E) (D s : ℝ) : ℝ :=
  relative K x D s / mass (K : Set E) s

variable [InnerProductSpace ℝ E]

theorem parity_partition (hr : Representatives 2 rep) (h : Converges K x D s) :
    relative K x D s = ∑ i, bucket K (x + rep i) D s := by
  have h' : Summable fun k : K => energy D s (x + k) := h
  rw [relative, partition hr h']
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
  simp only [AddSubgroup.coe_add, two_smul, add_assoc]

/-- Both bounds are uniform in the target, including when there are
several closest lattice points. -/
theorem normalized_bounds (hr : Representatives 2 rep)
    (h : Converges K x D (Real.sqrt 2 * s)) (hD : ∀ i : K, D ≤ ‖x+i‖^2)
    (hmin : ∃ i : K, ‖x+i‖^2 = D) :
    1 ≤ normalized K x D s ∧ normalized K x D s ≤ (Fintype.card ι : ℝ) := by
  have sm := h.narrow hD
  have hw := mass_pos (centered_from_shift sm).1
  rw [normalized, le_div_iff₀ hw, one_mul, div_le_iff₀ hw]
  refine ⟨relative_lower sm hmin, ?_⟩
  rw [parity_partition hr sm]
  calc
    _ ≤ ∑ _i : ι, mass (K : Set E) s := Finset.sum_le_sum fun i _ =>
      (bucket_narrow h hD (rep i)).trans (bucket_le_mass h hD (rep i))
    _ = _ := by simp

theorem normalized_le_two_pow (b : K ≃+ (Fin n → ℤ))
    (h : Converges K x D (Real.sqrt 2 * s)) (hD : ∀ i : K, D ≤ ‖x+i‖^2)
    (hmin : ∃ i : K, ‖x+i‖^2 = D) :
    1 ≤ normalized K x D s ∧ normalized K x D s ≤ (2:ℝ)^n := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    normalized_bounds (digits_representatives b (by decide : 0 < 2)) h hD hmin

/-- A split into classes that might contain near points and classes for
which every squared-distance excess is at least `δ`. -/
theorem normalized_split (hr : Representatives 2 rep)
    (h : Converges K x D (Real.sqrt 2 * s)) (hD : ∀ i : K, D ≤ ‖x+i‖^2)
    (good : Finset ι) (δ : ℝ)
    (far : ∀ i ∉ good, ∀ k : K, δ ≤ ‖x + rep i + (2:ℝ) • (k:E)‖^2 - D) :
    normalized K x D s ≤ good.card +
      ((Fintype.card ι : ℝ) - good.card) * Real.exp (-Real.pi * δ / (2*s^2)) := by
  classical
  let W := mass (K : Set E) s
  let q := Real.exp (-Real.pi * δ / (2*s^2))
  have sm := h.narrow hD
  have hw := mass_pos (centered_from_shift sm).1
  rw [normalized, div_le_iff₀ hw, parity_partition hr sm]
  have hx : ∀ i : ι, bucket K (x + rep i) D s ≤ if i ∈ good then W else q*W := by
    intro i
    split
    · exact (bucket_narrow h hD _).trans (bucket_le_mass h hD _)
    · rename_i hi
      exact bucket_tail h hD _ _ (far i hi)
  refine (Finset.sum_le_sum (fun i _ => hx i)).trans (le_of_eq ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ good)]
  have hg : Finset.univ.filter (fun i => i ∈ good) = good := by ext; simp
  rw [hg]
  rw [Finset.sum_congr (s₁ := good) (s₂ := good) (g := fun _ => W) rfl
    (fun i hi => by simp [hi])]
  rw [Finset.sum_congr (s₁ := Finset.univ.filter (fun i => i ∉ good))
    (s₂ := Finset.univ.filter (fun i => i ∉ good)) (g := fun _ => q*W) rfl
    (fun i hi => by simp [(Finset.mem_filter.mp hi).2])]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => i ∈ good)
  rw [hg, Finset.card_univ] at hcard
  have c : ((Finset.univ.filter (fun i => i ∉ good)).card : ℝ) =
      (Fintype.card ι : ℝ) - good.card :=
    eq_sub_of_add_eq (by exact_mod_cast (Nat.add_comm ..).trans hcard)
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, c]
  dsimp only [W, q]
  ring

end CVP.ParityMass
