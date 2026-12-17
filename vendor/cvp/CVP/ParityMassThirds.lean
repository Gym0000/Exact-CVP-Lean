module

public import CVP.ParityMassDigits
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-lattice translates and classes modulo three

Each point is normalized using its own translate of the original
lattice. A move by a lattice vector preserves this normalization, even
across points in a single class modulo three halves of the lattice.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityMass

open CVP.RankGap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E} {x y : E}
    {s : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ] {rep : ι → K} {reps₃ : κ → K}

/-- Squared distance to the lattice. Only the infimum is needed for the
upper bound, so no choice of a closest point is required. -/
def offset (K : AddSubgroup E) (x : E) : ℝ :=
  sInf (Set.range (fun k : K => ‖x+k‖^2))

theorem offset_le (K : AddSubgroup E) (x : E) (k : K) : offset K x ≤ ‖x+k‖^2 := by
  refine csInf_le ⟨0, ?_⟩ ⟨k, rfl⟩
  rintro _ ⟨j, rfl⟩
  exact sq_nonneg _

theorem offset_eq (K : AddSubgroup E) (x : E) (k : K) (h : ∀ j : K, ‖x+k‖^2 ≤ ‖x+j‖^2) :
    offset K x = ‖x+k‖^2 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨k, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact h j

theorem offset_add (x : E) (k : K) : offset K (x+k) = offset K x := by
  have eq : (fun j : K => ‖x + k + j‖^2) =
      (fun j : K => ‖x+j‖^2) ∘ (Equiv.addLeft k) := by
    funext
    simp [add_assoc]
  rw [offset, offset, eq, (Equiv.addLeft k).surjective.range_comp]

/-- The quantity U of a single translate. -/
def ratio (K : AddSubgroup E) (x : E) (s : ℝ) := normalized K x (offset K x) s

variable [InnerProductSpace ℝ E]

/-- Embed the integer coordinate index into the translated half-lattice. -/
def halfPoint (x : E) (z : E) : E := x + (1/2 : ℝ) • z

def halfWeight (K : AddSubgroup E) (x : E) (s : ℝ) (k : K) : ℝ :=
  energy (offset K (halfPoint x k)) s (halfPoint x k)

/-- Fixing the index modulo three gives a translate of 3K/2. -/
def thirds (x : E) (s : ℝ) (i : K) : ℝ :=
  ∑' k : K, halfWeight K x s (i + (3:ℕ) • k)

theorem half_add_two (x : E) (i k : K) :
    halfPoint x ((i + (2:ℕ) • k : K) : E) = halfPoint x i + k := by
  simp only [halfPoint, two_nsmul, AddSubgroup.coe_add]
  module

theorem halfWeight_add_two (x : E) (s : ℝ) (i k : K) :
    halfWeight K x s (i + (2:ℕ) • k) =
      energy (offset K (halfPoint x i)) s (halfPoint x i + k) := by
  rw [halfWeight, half_add_two, offset_add]

/-- Convergence at the finitely many half-lattice translates suffices.
No summability assumption on the new mod-three series is needed. -/
theorem half_summable (hr : Representatives 2 rep)
    (hs : ∀ i, Summable fun k : K => weight s (halfPoint x (rep i) + k)) :
    Summable (halfWeight K x s) := by
  let e := Equiv.ofBijective _ hr
  apply e.summable_iff.mp
  refine (summable_prod_of_nonneg (fun _ => (energy_pos ..).le)).mpr ⟨?_, ?_⟩
  · intro i
    have hi := summable_energy (hs i) (offset K (halfPoint x (rep i)))
    exact hi.congr fun k => (halfWeight_add_two x s (rep i) k).symm
  · exact (hasSum_fintype _).summable

theorem half_partition (hr : Representatives 2 rep) (hs : Summable (halfWeight K x s)) :
    ∑' k, halfWeight K x s k =
      ∑ i, relative K (halfPoint x (rep i)) (offset K (halfPoint x (rep i))) s := by
  rw [partition hr hs]
  exact Finset.sum_congr rfl fun i _ => tsum_congr (halfWeight_add_two x s (rep i))

/-- Move both endpoints inward. Their separate offsets are preserved
because each displacement is an element of the original lattice. -/
theorem move_inward (s : ℝ) (f : K) (hxy : x - y = (3/2 : ℝ) • (f:E)) :
    energy (offset K x) s x * energy (offset K y) s y =
      weight s (f:E) * energy (offset K (x-f)) s (x-f) *
        energy (offset K (y+f)) s (y+f) := by
  have innerEq := congrArg (fun z : E => ⟪z, (f:E)⟫_ℝ) hxy
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at innerEq
  have normEq : ‖x‖^2 + ‖y‖^2 = ‖(f:E)‖^2 + ‖x-f‖^2 + ‖y+f‖^2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    linarith only [innerEq]
  have hminus : offset K (x-f) = offset K x := by
    simpa only [AddSubgroup.coe_neg, sub_eq_add_neg] using offset_add x (-f)
  rw [hminus, offset_add, energy, energy, weight, energy, energy,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hx : ‖x‖^2 = ‖(f:E)‖^2 + ‖x-f‖^2 + ‖y+f‖^2 - ‖y‖^2 := by
    linarith only [normEq]
  rw [hx]
  ring

theorem half_mul_le (x : E) (s : ℝ) (i f k : K) :
    halfWeight K x s (i + (3:ℕ) • k) * halfWeight K x s (i + (3:ℕ) • (k-f)) ≤
      weight s (f:E) * halfWeight K x s (i - (2:ℕ) • f + (3:ℕ) • k) := by
  let p := halfPoint x ((i + (3:ℕ) • k : K) : E)
  let q := halfPoint x ((i + (3:ℕ) • (k-f) : K) : E)
  have diff : p - q = (3/2:ℝ) • (f:E) := by
    simp only [p, q, halfPoint, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul]
    module
  have inside : halfPoint x ((i - (2:ℕ) • f + (3:ℕ) • k : K) : E) = p - f := by
    simp only [p, halfPoint, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul]
    module
  have bound : energy (offset K (q+f)) s (q+f) ≤ 1 :=
    energy_le_one (by simpa using offset_le K (q+f) 0) _
  unfold halfWeight
  rw [inside, move_inward s f diff]
  exact mul_le_of_le_one_right (mul_nonneg (weight_pos ..).le (energy_pos ..).le) bound

private theorem third_injective (i : K) :
    Function.Injective (fun k : K => i + (3:ℕ) • k) := by
  intro a b eq
  have he := congrArg (fun p : K => (p:E)) (add_left_cancel eq)
  apply Subtype.ext
  apply smul_right_injective E (by norm_num : ((3:ℕ):ℝ) ≠ 0)
  change ((3 : ℕ) : ℝ) • (a:E) = ((3 : ℕ) : ℝ) • (b:E)
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact he

theorem thirds_le_mass (hs : Summable (halfWeight K x s)) (i : K) :
    thirds x s i ≤ mass (K : Set E) s := by
  have he : Converges K x (offset K x) s := by
    have h := hs.comp_injective (class_injective K 0)
    refine h.congr fun k => ?_
    rw [Function.comp_apply, halfWeight_add_two]
    simp [halfPoint]
  have hw : Summable fun k : K => weight s (k:E) := (centered_from_shift he).1
  let F := fun j : K => thirds x s j
  have hn (j : K) : 0 ≤ F j := tsum_nonneg fun _ => (energy_pos ..).le
  have sm (j : K) : Summable fun k : K => halfWeight K x s (j + (3:ℕ) • k) :=
    hs.comp_injective (third_injective j)
  have hb : BddAbove (Set.range F) := by
    refine ⟨∑' k, halfWeight K x s k, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact Summable.tsum_le_tsum_of_inj _ (third_injective j)
      (fun _ _ => (energy_pos ..).le) (fun _ => le_rfl) (sm j) hs
  refine bounded_of_square (F := F) hn hb (mass_pos (centered_from_shift he).1).le ?_ i
  intro j
  obtain ⟨rows, sum, eq⟩ := square_rows (sm j) (fun _ => (energy_pos ..).le)
  refine eq.trans_le ?_
  have step (f : K) :
      ∑' k : K, halfWeight K x s (j + (3:ℕ) • k) * halfWeight K x s (j + (3:ℕ) • (k-f)) ≤
        weight s (f:E) * (⨆ p, F p) := by
    have le := (rows f).tsum_le_tsum (half_mul_le x s j f)
      ((sm (j - (2:ℕ) • f)).mul_left _)
    rw [tsum_mul_left] at le
    exact le.trans (mul_le_mul_of_nonneg_left (le_ciSup hb _) (weight_pos ..).le)
  have le := sum.tsum_le_tsum step (hw.mul_right _)
  rw [tsum_mul_right] at le
  exact le

/-- Normalized mass summed over every half-lattice translate is bounded
by the number of classes modulo three. -/
theorem half_ratio_sum (h₂ : Representatives 2 rep) (h₃ : Representatives 3 reps₃)
    (hs : ∀ i, Summable fun k : K => weight s (halfPoint x (rep i) + k)) :
    ∑ i, ratio K (halfPoint x (rep i)) s ≤ (Fintype.card κ : ℝ) := by
  have hm := half_summable h₂ hs
  obtain ⟨⟨i,_⟩, _⟩ := h₂.2 0
  have hp := mass_pos (centered_from_shift (K := K) (x := halfPoint x (rep i))
    (D := 0) (s := s) (by simp only [Converges, energy_zero]; exact hs i)).1
  unfold ratio normalized
  rw [← Finset.sum_div, div_le_iff₀ hp, ← half_partition h₂ hm, partition h₃ hm]
  calc
    _ ≤ ∑ _j : κ, mass (K : Set E) s :=
      Finset.sum_le_sum fun j _ => thirds_le_mass hm (reps₃ j)
    _ = _ := by simp

theorem half_ratio_le_three_pow {n : ℕ} (b : K ≃+ (Fin n → ℤ))
    (hs : ∀ i, Summable fun k : K => weight s (halfPoint x (digits b 2 i : K) + k)) :
    ∑ i, ratio K (halfPoint x (digits b 2 i : K)) s ≤ (3:ℝ)^n := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    half_ratio_sum (digits_representatives b (by decide : 0 < 2))
      (digits_representatives b (by decide : 0 < 3)) hs

end CVP.ParityMass
