module

public import CVP.GaussianMass
public import CVP.ParityMassDigits
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Products of translates and the centered maximum

Split two independent lattice indices by the parity of their sum.
The sum and difference have the same parity. This gives a scalar
product of two finite vectors of bucket masses. Bounding each product
by the mean of the two squares suffices, with no Fourier or determinant
assumption. In particular the subgroup need not have full ambient rank.
-/

@[expose] public section
noncomputable section
namespace CVP.GaussianMass
open RankGap ParityMass
open scoped InnerProductSpace

section Reindex
variable {G ι : Type*} [AddCommGroup G] {rep : ι → G}

/-- The two new coordinates are the sum and difference after removing
their common residue and dividing by two. -/
def pairMap (rep : ι → G) (z : ι × G × G) : G × G :=
  (rep z.1 + z.2.1 + z.2.2, z.2.1 - z.2.2)

theorem pairMap_bijective (hr : Representatives 2 rep) :
    Function.Bijective (pairMap rep) := by
  constructor
  · rintro ⟨i,a,b⟩ ⟨j,c,d⟩ eq
    have h₁ : rep i + a + b = rep j + c + d := congrArg Prod.fst eq
    have h₂ : a - b = c - d := congrArg Prod.snd eq
    have h : (i,a) = (j,c) := by
      apply hr.1
      change rep i + (2:ℕ) • a = rep j + (2:ℕ) • c
      rw [two_nsmul, two_nsmul]
      calc
        _ = (rep i + a + b) + (a-b) := by abel
        _ = (rep j + c + d) + (c-d) := by rw [h₁, h₂]
        _ = _ := by abel
    cases h
    rw [sub_right_inj.mp h₂]
  · rintro ⟨a,b⟩
    obtain ⟨⟨i,u⟩, he⟩ := hr.2 (a+b)
    change rep i + (2:ℕ) • u = a+b at he
    rw [two_nsmul] at he
    refine ⟨(i, u, u-b), Prod.ext ?_ ?_⟩
    · change rep i + u + (u-b) = a
      rw [← add_sub_assoc, add_assoc, he, add_sub_cancel_right]
    · exact sub_sub_cancel ..

end Reindex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : AddSubgroup E} {s : ℝ} {ι : Type*} [Fintype ι] {rep : ι → K}

/-- Arbitrary translates, not just the square of one bucket. -/
theorem product_split (hr : Representatives 2 rep) (x y : E)
    (hx : Summable (fun k : K => weight s (x+k)))
    (hy : Summable (fun k : K => weight s (y+k))) :
    shifted K s x * shifted K s y =
      ∑ i, bucket K (x+y+rep i) 0 (Real.sqrt 2*s) *
        bucket K (x-y+rep i) 0 (Real.sqrt 2*s) := by
  let f := fun z : K × K => weight s (x+z.1) * weight s (y+z.2)
  let e := Equiv.ofBijective _ (pairMap_bijective hr)
  have hs : Summable f := hx.mul_of_nonneg hy (fun _ => (weight_pos ..).le)
    (fun _ => (weight_pos ..).le)
  have h : Summable (fun c => f (e c)) := e.summable_iff.mpr hs
  rw [shifted, shifted, hx.tsum_mul_tsum hy hs, ← e.tsum_eq f, h.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.prod_factor i).tsum_prod]
  have eq (a b : K) :
      f (e (i,a,b)) =
        energy 0 (Real.sqrt 2*s) (x+y+rep i+(2:ℝ) • (a:E)) *
        energy 0 (Real.sqrt 2*s) (x-y+rep i+(2:ℝ) • (b:E)) := by
    let z := x + ((rep i + a + b : K) : E)
    let w := y + ((a - b : K) : E)
    have sum : x+y+rep i+(2:ℝ) • (a:E) = z+w := by
      simp only [z, w, AddSubgroup.coe_add, AddSubgroup.coe_sub, two_smul]
      abel
    have diff : x-y+rep i+(2:ℝ) • (b:E) = z-w := by
      simp only [z, w, AddSubgroup.coe_add, AddSubgroup.coe_sub, two_smul]
      abel
    rw [sum, diff, parallelogram, energy_zero, mul_comm]
    rfl
  simp_rw [eq, tsum_mul_left, tsum_mul_right]
  rfl

variable [FiniteDimensional ℝ E] [DiscreteTopology K]

/-- A finite midpoint inequality valid for two arbitrary shifts. -/
theorem midpoint (K : AddSubgroup E) [DiscreteTopology K] (hs : 0 < s) (x y : E) :
    2 * (shifted K s x * shifted K s y) ≤
      (shifted K s (x+y) + shifted K s (x-y)) * mass (K : Set E) s := by
  let rep := digits (coords K) 2
  have hr : Representatives 2 rep := digits_representatives _ (by decide)
  have sqsum (v : E) : shifted K s v * mass (K : Set E) s =
      ∑ i, bucket K (v+rep i) 0 (Real.sqrt 2*s) * bucket K (v+rep i) 0 (Real.sqrt 2*s) := by
    simpa only [shift_zero, add_zero, sub_zero] using
      product_split hr v 0 (summable K hs _) (summable K hs _)
  rw [product_split hr x y (summable K hs _) (summable K hs _),
    add_mul, sqsum, sqsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (bucket K (x+y+rep i) 0 (Real.sqrt 2*s) -
    bucket K (x-y+rep i) 0 (Real.sqrt 2*s))]

/-- The origin maximizes the mass, also for shifts outside the span. -/
theorem centered (K : AddSubgroup E) [DiscreteTopology K] (hs : 0 < s) (x : E) :
    shifted K s x ≤ mass (K : Set E) s := by
  have b : BddAbove (Set.range (shifted K s)) :=
    ⟨mass (K : Set E) (2*s), by rintro _ ⟨y,rfl⟩; exact coarse K hs y⟩
  have hw := (mass_pos (finite_mass K hs)).le
  apply bounded_of_square (F := shifted K s) (shift_nonneg K s) b hw _ x
  intro y
  have h := midpoint K hs y y
  have hy := add_le_add (le_ciSup b (y+y)) (le_ciSup b (y-y))
  linarith only [h, mul_le_mul_of_nonneg_right hy hw]

/-- Only the double of b must belong to the subgroup. -/
theorem shift_product (hs : 0 < s) (x b : E) (hb : b+b ∈ K) :
    shifted K s x * shifted K s b ≤ shifted K s (x+b) * mass (K : Set E) s := by
  have h := midpoint K hs x b
  have eq : shifted K s (x+b) = shifted K s (x-b) := by
    simpa only [show x-b+(b+b) = x+b by abel] using periodic K s (x-b) hb
  rw [← eq] at h
  linarith only [h]

end CVP.GaussianMass
