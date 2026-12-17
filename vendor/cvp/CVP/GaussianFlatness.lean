module

public import CVP.GaussianConvolution
public import CVP.Spread
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One centered defect controls all shifts and all larger widths

The transversal describes a finite quotient killed by two. The proof
works at arbitrary index and arbitrary ambient codimension. First compare
the shifted masses on the finite quotient. The convolution lemma then
widens the two inequalities before dividing by the positive mass.
-/

@[expose] public section
noncomputable section
namespace CVP.GaussianMass
open RankGap

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    {K L : AddSubgroup E} {rep : ι → L} {s v : ℝ}

/-- A finite list of representatives for L/K with no repetitions. -/
structure BinaryQuotient (K L : AddSubgroup E) (rep : ι → L) : Prop where
  sub : K ≤ L
  twice : ∀ a : L, (a:E) + a ∈ K
  bijective : Function.Bijective (fun p : ι × K => rep p.1 + AddSubgroup.inclusion sub p.2)

variable [Fintype ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem BinaryQuotient.sum (h : BinaryQuotient K L rep) (hs : 0 < s) (x : E) :
    ∑ i, shifted K s (x + rep i) = shifted L s x := by
  let e := Equiv.ofBijective _ h.bijective
  let f := fun a : L => weight s (x+a)
  have hsum : Summable (fun z => f (e z)) := e.summable_iff.mpr (summable L hs x)
  refine Eq.trans ?_ ((hsum.tsum_prod.symm).trans (e.tsum_eq f))
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
  change weight s (x+rep i+(k:E)) = weight s (x + ((rep i + AddSubgroup.inclusion h.sub k : L) : E))
  rw [AddSubgroup.coe_add, AddSubgroup.coe_inclusion, add_assoc]

/-- The probability of the central coset dominates every translate
when both the numerator and the denominator are shifted together. -/
theorem BinaryQuotient.upper (h : BinaryQuotient K L rep) (hs : 0 < s) (x : E) :
    shifted K s x * mass (L:Set E) s ≤ shifted L s x * mass (K:Set E) s := by
  let _ : DiscreteTopology K := DiscreteTopology.of_subset
    (s := (L:Set E)) (t := (K:Set E)) inferInstance h.sub
  have e : ∑ i, shifted K s (rep i) = mass (L:Set E) s := by
    simpa only [zero_add, shift_zero] using h.sum hs 0
  rw [← e, ← h.sum hs x, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => shift_product hs _ _ (h.twice _)

theorem BinaryQuotient.ratio (h : BinaryQuotient K L rep) (hs : 0 < s) (x : E) :
    shifted K s x / shifted L s x ≤ mass (K:Set E) s / mass (L:Set E) s :=
  (div_le_div_iff₀ (shift_pos L hs x) (mass_pos (finite_mass L hs))).mpr
    ((h.upper hs x).trans_eq (mul_comm ..))

/-- The simultaneous estimate at the starting width. -/
theorem BinaryQuotient.flat (h : BinaryQuotient K L rep) (hs : 0 < s) (x : E) :
    |(Fintype.card ι:ℝ) * (shifted K s x / shifted L s x) - 1| ≤
      (Fintype.card ι:ℝ) * (mass (K:Set E) s / mass (L:Set E) s) - 1 := by
  let _ : DiscreteTopology K := DiscreteTopology.of_subset
    (s := (L:Set E)) (t := (K:Set E)) inferInstance h.sub
  have W := mass_pos (finite_mass L hs)
  have X := shift_pos L hs x
  let p := fun i => shifted K s (x+rep i) / shifted L s x
  let q := fun i => shifted K s (rep i) / mass (L:Set E) s
  refine CVP.FiniteMass.spread p q _ _
    (div_pos (mass_pos (finite_mass K hs)) W) ?_ ?_ ?_ ?_ ?_ (h.ratio hs x)
  · simp only [p, div_eq_mul_inv, ← Finset.sum_mul, h.sum hs x, mul_inv_cancel₀ X.ne']
  · have e := h.sum hs 0
    simp only [zero_add, shift_zero] at e
    simp only [q, div_eq_mul_inv, ← Finset.sum_mul, e, mul_inv_cancel₀ W.ne']
  · intro i
    have hp := h.ratio hs (x+(rep i:E))
    rw [periodic L s x (rep i).property] at hp
    exact hp
  · intro i
    exact div_le_div_of_nonneg_right (centered K hs _) W.le
  · intro i
    have hx := shift_product hs (x + rep i) (rep i) (h.twice (rep i))
    rw [add_assoc, periodic K _ _ (h.twice _)] at hx
    unfold p q
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right hx (mul_nonneg X.le W.le)

/-- The error budget uses the initial centered ratio even at a later
width, uniformly in the shift. -/
theorem BinaryQuotient.widen_flat (h : BinaryQuotient K L rep)
    (hs : 0 < s) (hsv : s ≤ v) (x : E) :
    |(Fintype.card ι:ℝ) * (shifted K v x / shifted L v x) - 1| ≤
      (Fintype.card ι:ℝ) * (mass (K:Set E) s / mass (L:Set E) s) - 1 := by
  let _ : DiscreteTopology K := DiscreteTopology.of_subset
    (s := (L:Set E)) (t := (K:Set E)) inferInstance h.sub
  let I : ℝ := Fintype.card ι
  let d := I * (mass (K:Set E) s / mass (L:Set E) s) - 1
  have bounds (y : E) : (1-d) * shifted L s y ≤ I * shifted K s y ∧
      I * shifted K s y ≤ (1+d) * shifted L s y := by
    have h' : |I * (shifted K s y / shifted L s y) - 1| ≤ d := h.flat hs y
    rw [← mul_div_assoc, abs_le] at h'
    exact ⟨(le_div_iff₀ (shift_pos L hs y)).mp (by linarith only [h']),
      (div_le_iff₀ (shift_pos L hs y)).mp (by linarith only [h'])⟩
  have hv := shift_pos L (hs.trans_le hsv) x
  have low := (le_div_iff₀ hv).mpr (widen L K hs hsv (fun y => (bounds y).1) x)
  have high := (div_le_iff₀ hv).mpr (widen K L hs hsv (fun y => (bounds y).2) x)
  change |I * (shifted K v x / shifted L v x) - 1| ≤ d
  rw [← mul_div_assoc, abs_le]
  constructor <;> linarith only [low, high]

end CVP.GaussianMass
