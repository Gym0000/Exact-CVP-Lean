import CVP.LayerMass
import CVP.CircleTree
import CVP.OnlinePairing

/-!
# One layer of the circular integer tree

The implemented key and integer midpoint pick out an ordered-pair fiber.
Restricting the reference mass to this fiber lets us evaluate it with
`CVP.MidpointFiber.chain_energy`.

* `mass_onLevel` identifies the fiber for arbitrary extended weights.
* `mass_childWeight` gives the pointwise Gaussian formula at `b u`.
* `mass_childWeight_eq` gives the same result as a function equality.
-/

noncomputable section

namespace CVPRelease.Fiber

open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging
open scoped ENNReal

variable {d m n : ℕ}

section Keys

variable {G : Type*} [AddCommGroup G]
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : G ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- Equality of the implemented keys means congruence modulo twice the
parent group. At the root the implementation takes parity in basis `b`. -/
theorem key_eq_iff (j : ℕ) (x y : G) :
    (CircleTree.rules e M b order).key j (b x) =
      (CircleTree.rules e M b order).key j (b y) ↔
    x - y ∈ (level e M j).map (ParityLift.twice G) := by
  cases j with
  | zero =>
    change digits 2 (b x) = digits 2 (b y) ↔ _
    rw [digits_eq_iff, level_zero, AddSubgroup.mem_map]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨b.symm v, AddSubgroup.mem_top _, b.injective ?_⟩
      change b (b.symm v + b.symm v) = b (x - y)
      rw [map_add, map_sub, AddEquiv.apply_symm_apply, hv, two_nsmul]
    · rintro ⟨z, _, hz⟩
      change z + z = x - y at hz
      exact ⟨b z, by rw [← map_sub, ← hz, map_add, two_nsmul]⟩
  | succ j =>
    change vectorKey e M b order (j+1) (b x) = vectorKey e M b order (j+1) (b y) ↔ _
    exact vectorKey_eq_iff e M b order (j+1) x y

/-- On child-level inputs, the two tests in the pushforward give precisely
the parent-level condition and the exact sum. The pairs are ordered. -/
theorem fork_iff (j : ℕ) (u x y : G) (hx : x ∈ level e M (j+1))
    (hy : y ∈ level e M (j+1)) :
    ((CircleTree.rules e M b order).key j (b x) =
        (CircleTree.rules e M b order).key j (b y) ∧
      (CircleTree.rules e M b order).combine j (b x) (b y) = b u) ↔
    u ∈ level e M j ∧ x + y = u + u := by
  rw [key_eq_iff]
  change (_ ∧ midpoint (b x) (b y) = b u) ↔ _
  constructor
  · rintro ⟨hk, hm⟩
    have h := midpoint_mem e M b j hy ((pairKey_eq_iff e M j x y).mpr hk)
    simpa only [hm, AddEquiv.symm_apply_apply] using h
  · rintro ⟨hu, hsum⟩
    obtain ⟨z, hz, he⟩ := MidpointFiber.diff_mem_twice _ _ (next_le e M j) u hu x y hx hy hsum
    refine ⟨⟨z, hz, he.symm⟩, ?_⟩
    funext i
    have hi := congrFun (congrArg b hsum) i
    simp only [map_add, Pi.add_apply] at hi
    change (b x i + b y i) / 2 = b u i
    omega

end Keys

section Pairs

variable {E : Type*} [AddCommGroup E] {L : AddSubgroup E}

/-- Ordered pairs in the subgroup with prescribed sum, in the ambient
coordinates used by `MidpointFiber.chain_energy`. -/
abbrev Pairs (V : AddSubgroup E) (a : E) :=
  {p : E × E // p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 + p.2 = a + a}

variable (W : AddSubgroup L) (u : L)

/-- Regard both endpoints of an ambient fiber as points in the original
lattice. This inclusion also transfers summability from the whole lattice. -/
def latticePair : Pairs (W.map L.subtype) (u : E) ↪ L × L where
  toFun p := (⟨p.val.1, AddSubgroup.map_subtype_le W p.property.1⟩,
              ⟨p.val.2, AddSubgroup.map_subtype_le W p.property.2.1⟩)
  inj' := by
    intro p q h
    exact Subtype.ext (congrArg (Prod.map L.subtype L.subtype) h)

variable (b : L ≃+ Vec n)

/-- Encode the two endpoints in the coefficient system of the tree. -/
def coeffPair : Pairs (W.map L.subtype) (u : E) ↪ Vec n × Vec n :=
  (latticePair W u).trans (b.toEquiv.prodCongr b.toEquiv).toEmbedding

theorem coeffPair_apply (p : Pairs (W.map L.subtype) (u : E)) :
    coeffPair W u b p = (b (latticePair W u p).1, b (latticePair W u p).2) := rfl

theorem mem_range_coeffPair (z : Vec n × Vec n) :
    z ∈ Set.range (coeffPair W u b) ↔
      b.symm z.1 ∈ W ∧ b.symm z.2 ∈ W ∧ b.symm z.1 + b.symm z.2 = u + u := by
  constructor
  · rintro ⟨p, rfl⟩
    simp only [coeffPair_apply, AddEquiv.symm_apply_apply]
    exact ⟨(AddSubgroup.mem_map_iff_mem L.subtype_injective).mp p.property.1,
      (AddSubgroup.mem_map_iff_mem L.subtype_injective).mp p.property.2.1,
      Subtype.ext p.property.2.2⟩
  · rintro ⟨hx, hy, hsum⟩
    refine ⟨⟨((b.symm z.1 : E), (b.symm z.2 : E)), ⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩,
      congrArg L.subtype hsum⟩, ?_⟩
    exact Prod.ext (b.apply_symm_apply z.1) (b.apply_symm_apply z.2)

open scoped Classical in
/-- Restrict a coefficient sum to the image of the fiber. No finiteness or
positivity condition on the support is needed for this reindexing. -/
theorem tsum_coeffPair (F : E × E → ℝ≥0∞) :
    (∑' z : Vec n × Vec n,
      if b.symm z.1 ∈ W ∧ b.symm z.2 ∈ W ∧ b.symm z.1 + b.symm z.2 = u + u
      then F (b.symm z.1, b.symm z.2) else 0) =
    ∑' p : Pairs (W.map L.subtype) (u : E), F p.val := by
  refine ((coeffPair W u b).injective.tsum_eq ?_).symm.trans ?_
  · intro z hz
    rw [mem_range_coeffPair]
    by_contra h
    exact hz (ite_eq_right h)
  · refine tsum_congr fun p => ?_
    rw [ite_eq_left ((mem_range_coeffPair W u b _).mp (Set.mem_range_self p))]
    simp only [coeffPair_apply, AddEquiv.symm_apply_apply]
    rfl

/-- Restrict the summable product on the full lattice to the ordered
fiber before converting the real sum to an extended nonnegative real. -/
theorem tsum_pairs_ofReal (g : E → ℝ) (hn : ∀ x, 0 ≤ g x) (hg : Summable fun x : L => g x) :
    (∑' p : Pairs (W.map L.subtype) (u : E),
      ENNReal.ofReal (g p.val.1) * ENNReal.ofReal (g p.val.2)) =
    ENNReal.ofReal (∑' p : Pairs (W.map L.subtype) (u : E), g p.val.1 * g p.val.2) := by
  have hprod := hg.mul_of_nonneg hg (fun x => hn x) (fun x => hn x)
  have hp : Summable (fun p : Pairs (W.map L.subtype) (u : E) => g p.val.1 * g p.val.2) :=
    hprod.comp_injective (latticePair W u).injective
  rw [ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (hn _) (hn _)) hp]
  exact tsum_congr fun p => (ENNReal.ofReal_mul (hn p.val.1)).symm

end Pairs

section Transfer

open scoped Classical

variable {E : Type*} [AddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- Read an ambient weight in integer coordinates, keeping only the given
subgroup of the lattice. -/
def onLevel (W : AddSubgroup L) (b : L ≃+ Vec n) (f : E → ℝ≥0∞) (z : Vec n) : ℝ≥0∞ :=
  if b.symm z ∈ W then f (b.symm z) else 0

/-- One application of the actual reference recurrence, for arbitrary
nonnegative extended weights. The tree discards every pair whose midpoint
is outside the parent level. -/
theorem mass_onLevel (j : ℕ) (u : L) (f : E → ℝ≥0∞) :
    GroupMoments.mass (TreeInduction.below (CircleTree.rules e M b order) j)
      (onLevel (level e M (j+1)) b f) (b u) =
    if u ∈ level e M j then
      ∑' p : Pairs ((level e M (j+1)).map L.subtype) (u : E), f p.val.1 * f p.val.2
    else 0 := by
  calc
    _ = ∑' z : Vec n × Vec n,
        if u ∈ level e M j ∧ b.symm z.1 ∈ level e M (j+1) ∧ b.symm z.2 ∈ level e M (j+1) ∧
            b.symm z.1 + b.symm z.2 = u + u
        then f (b.symm z.1) * f (b.symm z.2) else 0 := by
      simp only [GroupMoments.mass, TreeInduction.below, zero_add, PairMoments.reference,
        PairMoments.pushMass, PairMoments.avg, PairMoments.equalKeys]
      refine tsum_congr ?_
      rintro ⟨v, w⟩
      obtain ⟨x, rfl⟩ := b.surjective v
      obtain ⟨y, rfl⟩ := b.surjective w
      by_cases hx : x ∈ level e M (j+1)
      · by_cases hy : y ∈ level e M (j+1)
        · simp only [onLevel, AddEquiv.symm_apply_apply, hx, hy, ↓reduceIte, true_and,
            ← fork_iff e M b order j u x y hx hy, ite_and]
          split <;> simp
        · simp [onLevel, hy]
      · simp [onLevel, hx]
    _ = _ := by
      by_cases hu : u ∈ level e M j
      · simp only [hu, true_and, ↓reduceIte]
        exact tsum_coeffPair (level e M (j+1)) u b (fun p => f p.1 * f p.2)
      · simp [hu]

end Transfer

section Energy

open CVP.ParityMass
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- Reference weights supplied to layer `j`. The child width is `√2 * s`
and the offset `D` is shared by both endpoints. -/
def childWeight (j : ℕ) (t : E) (s D c : ℝ) : Vec n → ℝ≥0∞ :=
  onLevel (level e M (j+1)) b
    (fun x => ENNReal.ofReal (c * energy D (Real.sqrt 2 * s) (x - t)))

theorem childWeight_apply (j : ℕ) (t : E) (s D c : ℝ) (z : Vec n) :
    childWeight e M b j t s D c z =
      if b.symm z ∈ level e M (j+1)
      then ENNReal.ofReal (c * energy D (Real.sqrt 2 * s) ((b.symm z : E) - t))
      else 0 := rfl

/-- Outside the parent level there is no contributing pair, independently
of the Gaussian parameters. -/
theorem mass_childWeight_of_notMem (j : ℕ) (u : L) (hu : u ∉ level e M j)
    (t : E) (s D c : ℝ) :
    GroupMoments.mass (TreeInduction.below (CircleTree.rules e M b order) j)
      (childWeight e M b j t s D c) (b u) = 0 := by
  rw [childWeight, mass_onLevel, ite_eq_right hu]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- Gaussian convergence on the original lattice with arbitrary shift,
offset and multiplier. The width enters through its square. -/
theorem summable_scaled_energy (L : AddSubgroup E) [DiscreteTopology L]
    (t : E) {w : ℝ} (hw : w ≠ 0) (D c : ℝ) :
    Summable fun x : L => c * energy D w ((x : E) - t) := by
  have h := summable_energy (GaussianMass.summable L (abs_pos.mpr hw) (-t)) D
  refine (h.mul_left c).congr fun x => ?_
  rw [sub_eq_add_neg, add_comm (x : E), energy, energy, sq_abs]

/-- The child weights have finite total mass. -/
theorem childWeight_finite (j : ℕ) (t : E) {s : ℝ} (hs : s ≠ 0) (D c : ℝ) :
    PairMoments.FiniteMass (childWeight e M b j t s D c) := by
  have hw : Real.sqrt 2 * s ≠ 0 := mul_ne_zero (by positivity) hs
  have h := (summable_scaled_energy L t hw D c).comp_injective b.symm.injective
  refine ne_top_of_le_ne_top h.tsum_ofReal_ne_top (tsum_le_tsum fun z => ?_)
  rw [childWeight_apply]
  split
  · exact le_rfl
  · exact zero_le

/-- On the parent level the entire ordered-pair sum is the shifted
Gaussian mass of the actual successor subgroup times the parent energy. -/
theorem mass_childWeight_of_mem (j : ℕ) (u : L) (hu : u ∈ level e M j)
    (t : E) (s D c : ℝ) (hs : s ≠ 0) (hc : 0 ≤ c) :
    GroupMoments.mass (TreeInduction.below (CircleTree.rules e M b order) j)
      (childWeight e M b j t s D c) (b u) =
    ENNReal.ofReal (c^2 * energy D s ((u : E) - t) *
      RankGap.shifted ((level e M (j+1)).map L.subtype) s (-(u : E))) := by
  have hw : Real.sqrt 2 * s ≠ 0 := mul_ne_zero (by positivity) hs
  let g : E → ℝ := fun x => c * energy D (Real.sqrt 2 * s) (x - t)
  have hn (x : E) : 0 ≤ g x := mul_nonneg hc (energy_pos ..).le
  rw [childWeight, mass_onLevel, ite_eq_left hu]
  exact (tsum_pairs_ofReal (level e M (j+1)) u g hn (summable_scaled_energy L t hw D c)).trans
    (congrArg ENNReal.ofReal (MidpointFiber.chain_energy L e M j u hu t s D c))

/-- Pointwise local transfer for the circular tree, including ordinary
parity at `j = 0`. This is the mass of one group, before any group count. -/
theorem mass_childWeight (j : ℕ) (u : L) (t : E) (s D c : ℝ) (hs : s ≠ 0) (hc : 0 ≤ c) :
    GroupMoments.mass (TreeInduction.below (CircleTree.rules e M b order) j)
      (childWeight e M b j t s D c) (b u) =
    if u ∈ level e M j then
      ENNReal.ofReal (c^2 * energy D s ((u : E) - t) *
        RankGap.shifted ((level e M (j+1)).map L.subtype) s (-(u : E)))
    else 0 := by
  split
  · exact mass_childWeight_of_mem e M b order j u ‹_› t s D c hs hc
  · exact mass_childWeight_of_notMem e M b order j u ‹_› t s D c

/-- The unshifted tree uses ordinary parity at its root. Every lattice
point is a possible parent, and the fiber still uses level one. -/
theorem mass_childWeight_root (u : L) (t : E) (s D c : ℝ) (hs : s ≠ 0) (hc : 0 ≤ c) :
    GroupMoments.mass (CircleTree.rules e M b order) (childWeight e M b 0 t s D c) (b u) =
    ENNReal.ofReal (c^2 * energy D s ((u : E) - t) *
      RankGap.shifted ((level e M 1).map L.subtype) s (-(u : E))) := by
  have hu : u ∈ level e M 0 := by
    rw [level_zero]
    exact AddSubgroup.mem_top _
  exact mass_childWeight_of_mem e M b order 0 u hu t s D c hs hc

/-- Function equality for substitution into a reference recurrence. -/
theorem mass_childWeight_eq (j : ℕ) (t : E) (s D c : ℝ) (hs : s ≠ 0) (hc : 0 ≤ c) :
    GroupMoments.mass (TreeInduction.below (CircleTree.rules e M b order) j)
      (childWeight e M b j t s D c) =
    onLevel (level e M j) b (fun x => ENNReal.ofReal
      (c^2 * energy D s (x - t) * RankGap.shifted ((level e M (j+1)).map L.subtype) s (-x))) := by
  funext z
  obtain ⟨u, rfl⟩ := b.surjective z
  rw [onLevel, AddEquiv.symm_apply_apply]
  exact mass_childWeight e M b order j u t s D c hs hc

end Energy

end CVPRelease.Fiber
