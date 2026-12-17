module

public import CVP.BinaryAverage
public import CVP.SplitDigits
public import CVP.Defect
public import CVP.GaussianGrowth
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform binary shear controls every shift and all wider Gaussians

Split integral coordinates into two blocks of arbitrary sizes. A matrix
A selects the kernel of (a,b) ↦ a - Ab on the binary digits. Positions
with b = 0 require separate treatment. No independence across lattice
points is used. The exceptional set is defined only after universally
quantifying over shifts and widths.
-/

@[expose] public section
noncomputable section
namespace CVP.BinaryShear
open GaussianMass RankGap BinaryFiber
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {r n : ℕ}
    (L : AddSubgroup E) (e : L ≃+ ((Fin r ⊕ Fin n) → ℤ))

def test (A : Maps r n) : L →+ (Fin r → Bit) where
  toFun x := (splitDigits e x).1 - A.mulVec (splitDigits e x).2
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
    abel

def selected (A : Maps r n) := (test L e A).ker.map L.subtype

theorem selected_le (A : Maps r n) : selected L e A ≤ L := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem mem_selected (A : Maps r n) (x : L) :
    (x:E) ∈ selected L e A ↔ test L e A x = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    have he : y = x := Subtype.ext h
    exact he ▸ AddMonoidHom.mem_ker.mp hy
  · intro h
    exact ⟨x, h, rfl⟩

theorem test_onto (A : Maps r n) : Function.Surjective (test L e A) := by
  intro y
  obtain ⟨x,hx⟩ := onto e (y,0)
  exact ⟨x, by simp [test, hx]⟩

/-- Every matrix has exactly the required quotient, even matrices of
rank zero. The upper coordinates themselves supply a section. -/
theorem quotient (A : Maps r n) :
    ∃ rep : (Fin r → Bit) → L, BinaryQuotient (selected L e A) L rep := by
  let f := test L e A
  let rep := Function.surjInv (test_onto L e A)
  let incl := AddSubgroup.inclusion (selected_le L e A)
  have sec (y) : f (rep y) = y := Function.surjInv_eq (test_onto L e A) y
  have ker (k : selected L e A) : f (incl k) = 0 :=
    (mem_selected L e A _).mp k.property
  refine ⟨rep, selected_le L e A, ?_, ?_⟩
  · intro a
    apply (mem_selected L e A (a+a)).mpr
    rw [map_add, ZModModule.add_self]
  · change Function.Bijective (fun p : (Fin r → Bit) × selected L e A => rep p.1 + incl p.2)
    constructor
    · rintro ⟨u,x⟩ ⟨v,y⟩ eq
      change rep u + incl x = rep v + incl y at eq
      have h := congrArg f eq
      rw [map_add, map_add, sec, sec, ker, ker, add_zero, add_zero] at h
      subst v
      exact Prod.ext rfl (AddSubgroup.inclusion_injective _ (add_left_cancel eq))
    · intro x
      have h : f (x - rep (f x)) = 0 := by rw [map_sub, sec, sub_self]
      let y : selected L e A := ⟨_, (mem_selected L e A _).mpr h⟩
      refine ⟨(f x, y), ?_⟩
      change rep (f x) + (x - rep (f x)) = x
      abel

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] {s : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem reindex (K : AddSubgroup E) (h : K ≤ L) (f : L → Prop)
    [DecidablePred f] (iff_mem : ∀ x : L, f x ↔ (x:E) ∈ K) (s : ℝ) :
    mass (K : Set E) s = ∑' x : L, if f x then weight s (x:E) else 0 := by
  let F := fun x : L => if f x then weight s (x:E) else 0
  have support : Function.support F ⊆ Set.range (AddSubgroup.inclusion h) := by
    intro x hx
    by_cases hf : f x
    · exact ⟨⟨x, (iff_mem x).mp hf⟩, rfl⟩
    · exact False.elim (hx (ite_eq_right hf))
  refine Eq.trans ?_ ((AddSubgroup.inclusion_injective h).tsum_eq support)
  exact tsum_congr fun x => (ite_eq_left ((iff_mem _).mpr x.property)).symm

/-- Summing over all maps eliminates the random shear with the precise
exceptional contribution of the all-even sublattice. -/
theorem mass_sum (hs : 0 < s) :
    (2:ℝ)^r * (∑ A : Maps r n, mass (selected L e A : Set E) s) ≤
      (Fintype.card (Maps r n):ℝ) * (mass (L:Set E) s + 2^r * mass (L:Set E) (s/2)) := by
  let w := fun x : L => weight s (x:E)
  have h := weighted (splitDigits e) w (fun _ => (weight_pos ..).le) (finite_mass L hs)
  have sel (A : Maps r n) : mass (selected L e A : Set E) s =
      ∑' x, part (splitDigits e) w A x := by
    apply reindex L _ (selected_le L e A)
      (fun x => A.mulVec (splitDigits e x).2 = (splitDigits e x).1)
    intro x
    rw [mem_selected]
    change _ ↔ (splitDigits e x).1 - A.mulVec (splitDigits e x).2 = 0
    exact eq_comm.trans sub_eq_zero.symm
  have ev : mass (L:Set E) (s/2) = ∑' x, evenPart (splitDigits e) w x := by
    rw [← double_mass]
    apply reindex L _ (double_quotient L).sub (fun x => splitDigits e x = 0)
    intro x
    rw [zero_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, eq⟩
      exact ⟨⟨y, hy⟩, Subtype.ext eq.symm⟩
  simp_rw [sel, ev]
  exact h

def bad (s δ : ℝ) : Finset (Maps r n) :=
  Finset.univ.filter fun A => ∃ v ≥ s, ∃ y : E,
    δ < |(2:ℝ)^r * (shifted (selected L e A) v y / shifted L v y) - 1|

/-- A single exceptional fraction suffices even for shifts and larger
widths chosen after seeing the matrix. The bound is cross-multiplied. -/
theorem exceptional (hs : 0 < s) (δ : ℝ) :
    δ * ((bad L e s δ).card : ℝ) ≤
      (Fintype.card (Maps r n) : ℝ) *
        ((2:ℝ)^r * mass (L:Set E) (s/2) / mass (L:Set E) s) := by
  have pos := mass_pos (finite_mass L hs)
  have card : (Fintype.card (Fin r → Bit) : ℝ) = 2^r := by
    simp [Bit, ZMod.card]
  refine CVP.FiniteMass.defect_markov_le _ (fun A => mass (selected L e A : Set E) s)
    _ _ _ _ pos ?_ (mass_sum L e hs) ?_
  · intro A
    obtain ⟨rep,h⟩ := quotient L e A
    have nonneg := (abs_nonneg _).trans (h.flat hs 0)
    rw [card, ← mul_div_assoc, sub_nonneg, le_div_iff₀ pos, one_mul] at nonneg
    exact nonneg
  · intro A hA
    obtain ⟨v, hv, y, bad⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨rep,h⟩ := quotient L e A
    have wide := h.widen_flat hs hv y
    rw [card] at wide
    exact bad.le.trans wide

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem uniform_of_not_bad {δ : ℝ} {A : Maps r n} (h : A ∉ bad L e s δ)
    {v : ℝ} (hv : s ≤ v) (y : E) :
    |(2:ℝ)^r * (shifted (selected L e A) v y / shifted L v y) - 1| ≤ δ := by
  exact le_of_not_gt fun H =>
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, y, H⟩)

/-- Joint failure probability for a matrix drawn uniformly from all binary maps. -/
theorem failure_fraction (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ)
    (gap : (2:ℝ)^r * mass (L:Set E) (s/2) / mass (L:Set E) s ≤ δ^2) :
    ((bad L e s δ).card : ℝ) / Fintype.card (Maps r n) ≤ δ := by
  have hp : (0:ℝ) < Fintype.card (Maps r n) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hp, ← mul_le_mul_iff_right₀ hδ]
  exact (exceptional L e hs δ).trans
    ((mul_le_mul_of_nonneg_left gap hp.le).trans_eq (by ring))

/-- For any admissible split of the intrinsic rank, a coordinate system
exists. The estimates also apply verbatim to a prescribed system. -/
def blocks (h : ParityMass.Discrete.rank L = r + n) :
    L ≃+ ((Fin r ⊕ Fin n) → ℤ) := by
  let σ : (Fin r ⊕ Fin n) ≃ Fin (ParityMass.Discrete.rank L) :=
    finSumFinEquiv.trans (finCongr h.symm)
  exact (coords L).trans
    { toFun := fun f => f ∘ σ
      invFun := fun f => f ∘ σ.symm
      left_inv := fun f => by funext i; simp
      right_inv := fun f => by funext i; simp
      map_add' := fun _ _ => rfl }

/-- A single matrix works for every coset, including queries that depend
on the selected matrix. The origin in the denominator is unchanged. -/
theorem exists_uniform (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1)
    (gap : (2:ℝ)^r * mass (L:Set E) (s/2) / mass (L:Set E) s ≤ δ^2) :
    ∃ A : Maps r n, ∀ v ≥ s, ∀ (x : E) (z : L),
      |(2:ℝ)^r * (shifted (selected L e A) v (x + z) / shifted L v x) - 1| ≤ δ := by
  have h := (failure_fraction L e hs hδ gap).trans_lt hlt
  have ne : ∃ A, A ∉ bad L e s δ := by
    by_contra! hfull
    have he : bad L e s δ = Finset.univ := Finset.eq_univ_of_forall hfull
    have hp : (0:ℝ) < Fintype.card (Maps r n) := by exact_mod_cast Fintype.card_pos
    rw [he, Finset.card_univ, div_self hp.ne'] at h
    exact (lt_irrefl _ h)
  obtain ⟨A,hA⟩ := ne
  refine ⟨A, fun v hv x z => ?_⟩
  simpa only [periodic L v x z.property] using uniform_of_not_bad L e hA hv (x+z)

end CVP.BinaryShear
