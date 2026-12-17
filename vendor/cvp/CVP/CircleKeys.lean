module

public import CVP.ShearBudget
public import CVP.IntegerAveraging
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# The cyclic doubling chain of an integral binary shear

The first step doubles thirteen blocks of d columns. Subsequent steps
double one block, continuing around the same fifteen blocks. The quotient
key records the sheared upper coordinates modulo the corresponding powers
of two. No invertibility hypothesis on the binary matrix is needed.
-/

@[expose] public section
namespace CVP.CircleKeys
open BinaryFiber BinaryShear RankGap GaussianMass ParityLift

/-- Number of blocks already doubled, counting repetitions. -/
def blocks : ℕ → ℕ
  | 0 => 0
  | j+1 => j+13

def count (d b i : ℕ) : ℕ :=
  b / 15 + if i < (b % 15)*d then 1 else 0

/-- Each complete circuit visits every column. The residual circuit
visits precisely its initial segment. -/
def visits (d j : ℕ) (i : Fin (15*d)) : ℕ :=
  count d (blocks j) i.val

theorem visits_le (d j : ℕ) (i : Fin (15*d)) :
    visits d j i ≤ (j+2)/3 := by
  cases j with
  | zero => simp [visits, blocks, count]
  | succ j =>
    simp only [visits, blocks]
    unfold count
    by_cases h : (j+13)%15 = 0
    · rw [h, zero_mul, ite_eq_right (Nat.not_lt_zero _)]
      omega
    · split <;> omega

theorem visits_step (d j : ℕ) (i : Fin (15*d)) :
    visits d j i ≤ visits d (j+1) i ∧ visits d (j+1) i ≤ visits d j i + 1 := by
  cases j with
  | zero => simp [visits, blocks, count]; split <;> omega
  | succ j =>
    simp only [visits, blocks]
    unfold count
    by_cases h : (j+1+13)%15 = 0
    · rw [h, zero_mul, ite_eq_right (Nat.not_lt_zero _)]
      split <;> omega
    · have hle := Nat.mul_le_mul_right d (show (j+13)%15 ≤ (j+1+13)%15 by omega)
      split_ifs <;> omega

theorem sum_visits (d j : ℕ) :
    ∑ i, visits d j i = blocks j * d := by
  have hle := Nat.mul_le_mul_right d (Nat.mod_lt (blocks j) (by decide : 0 < 15)).le
  simp only [visits, count, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt,
    min_eq_right hle, smul_eq_mul, mul_one]
  calc
    _ = (blocks j % 15 + 15 * (blocks j / 15)) * d := by ring
    _ = _ := by rw [Nat.mod_add_div]

section Coordinates
variable {G : Type*} [AddCommGroup G] {d m : ℕ}
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)

/-- The upper coordinates in the sheared basis. The lift of each
matrix entry is its canonical representative in {0,1}. -/
def upper : G →+ (Fin (15*d) → ℤ) where
  toFun x i := e x (.inl i) - ∑ k : Fin m, ((M i k).val:ℤ) * e x (.inr k)
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel

/-- A correction in the first coordinates leaves all suffix entries fixed. -/
def axial (z : Fin (15*d) → ℤ) : G := e.symm (Sum.elim z (fun _ => 0))

theorem upper_axial (z : Fin (15*d) → ℤ) : upper e M (axial e z) = z := by
  funext i
  simp [upper, axial]

/-- A key for the quotient by the first j doubling steps. -/
def residue (j : ℕ) : G →+ (∀ i : Fin (15*d), ZMod (2^visits d j i)) where
  toFun x i := (upper e M x i : ZMod (2^visits d j i))
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

def level (j : ℕ) : AddSubgroup G := (residue e M j).ker

theorem mem_level (j : ℕ) (x : G) :
    x ∈ level e M j ↔ ∀ i, (2:ℤ)^visits d j i ∣ upper e M x i := by
  rw [level, AddMonoidHom.mem_ker, funext_iff]
  simp only [residue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]

theorem residue_onto (j : ℕ) : Function.Surjective (residue e M j) := by
  intro y
  refine ⟨axial e (fun i => (y i).val), ?_⟩
  funext i
  simp [residue, upper_axial]

theorem index_level (j : ℕ) : (level e M j).index = 2^(blocks j * d) := by
  rw [level, AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (residue_onto e M j)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_pow_eq_pow_sum, sum_visits]

theorem level_zero : level e M 0 = ⊤ := by
  ext x
  simp [mem_level, visits, blocks, count]

theorem next_le (j : ℕ) : level e M (j+1) ≤ level e M j := by
  intro x hx
  exact (mem_level e M j x).mpr fun i =>
    dvd_trans (pow_dvd_pow _ (visits_step d j i).1) ((mem_level e M _ x).mp hx i)

theorem twice_mem_next (j : ℕ) {x : G} (hx : x ∈ level e M j) :
    x+x ∈ level e M (j+1) := by
  apply (mem_level e M _ _).mpr
  intro i
  rw [map_add, Pi.add_apply, ← two_mul]
  refine dvd_trans (pow_dvd_pow _ (visits_step d j i).2) ?_
  rw [pow_succ']
  exact mul_dvd_mul_left _ ((mem_level e M j x).mp hx i)

theorem twice_le_next (j : ℕ) :
    (level e M j).map (ParityLift.twice G) ≤ level e M (j+1) := by
  rintro _ ⟨x, hx, rfl⟩
  exact twice_mem_next e M j hx

theorem deep (j : ℕ) (x : G) : (2^((j+2)/3):ℕ) • x ∈ level e M j := by
  apply (mem_level e M j _).mpr
  intro i
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (visits_le d j i)) _

theorem relIndex_next (j : ℕ) :
    (level e M (j+1)).relIndex (level e M j) = 2^(if j = 0 then 13*d else d) := by
  have h : 0 < (level e M j).index := by rw [index_level]; exact pow_pos (by decide) _
  apply Nat.eq_of_mul_eq_mul_right h
  rw [AddSubgroup.relIndex_mul_index (next_le e M j), index_level, index_level, ← pow_add]
  congr 1
  cases j with
  | zero => simp [blocks]
  | succ j => simp [blocks]; ring

/-- Coordinates in the whole sheared basis. The inverse adds the
integral lift of the matrix times the unmodified suffix. -/
def shear : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ) where
  toFun x := Sum.elim (upper e M x) (fun k => e x (.inr k))
  invFun v := e.symm (Sum.elim (fun i =>
      v (.inl i) + ∑ k : Fin m, ((M i k).val:ℤ) * v (.inr k)) (fun k => v (.inr k)))
  left_inv x := by
    apply e.injective
    funext i
    cases i <;> simp [upper]
  right_inv v := by
    funext i
    cases i <;> simp [upper]
  map_add' x y := by
    funext i
    cases i <;> simp

/-- The column multipliers of the sheared basis. -/
def factor (d j : ℕ) : (Fin (15*d) ⊕ Fin m) → ℤ :=
  Sum.elim (fun i => 2^visits d j i) (fun _ => 1)

theorem mem_level_shear (j : ℕ) (x : G) :
    x ∈ level e M j ↔ ∀ i, factor d j i ∣ shear e M x i := by
  rw [mem_level]
  constructor
  · intro h i
    cases i with
    | inl i => exact h i
    | inr k => exact one_dvd _
  · exact fun h i => h (.inl i)

/-- The precise nonroot key modulo twice the jth lattice. This uses
ordinary integer remainders, including for negative inputs. -/
def pairKey (j : ℕ) (x : G) (i : Fin (15*d) ⊕ Fin m) : ℤ :=
  shear e M x i % (2 * factor d j i)

theorem pairKey_eq_iff (j : ℕ) (x y : G) :
    pairKey e M j x = pairKey e M j y ↔
      x - y ∈ (level e M j).map (ParityLift.twice G) := by
  have reduce : pairKey e M j x = pairKey e M j y ↔
      ∀ i, 2 * factor d j i ∣ shear e M (x-y) i := by
    rw [funext_iff]
    simp only [pairKey, map_sub, Pi.sub_apply, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.dvd_iff_emod_eq_zero]
  rw [reduce, AddSubgroup.mem_map]
  constructor
  · intro h
    choose a ha using h
    refine ⟨(shear e M).symm (fun i => factor d j i * a i), ?_, ?_⟩
    · rw [mem_level_shear, AddEquiv.apply_symm_apply]
      exact fun i => dvd_mul_right _ _
    · apply (shear e M).injective
      change shear e M (_ + _) = _
      rw [map_add, AddEquiv.apply_symm_apply]
      funext i
      rw [Pi.add_apply, ha i, mul_assoc, two_mul]
  · rintro ⟨z,hz,h⟩ i
    change z+z = x-y at h
    rw [← h, map_add, Pi.add_apply, ← two_mul]
    exact mul_dvd_mul_left _ ((mem_level_shear e M j z).mp hz i)

theorem pairKey_bound (j : ℕ) (x : G) (i : Fin (15*d) ⊕ Fin m) :
    0 ≤ pairKey e M j x i ∧ pairKey e M j x i < 2^(1+(j+2)/3) := by
  have hs : 0 < factor d j i ∧ factor d j i ≤ 2^((j+2)/3) := by
    cases i with
    | inl i =>
      exact ⟨pow_pos (by decide : (0:ℤ) < 2) _,
        pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (visits_le d j i)⟩
    | inr k => exact ⟨zero_lt_one, one_le_pow₀ (by decide : (1:ℤ) ≤ 2)⟩
  have hp := mul_pos (by decide : (0:ℤ) < 2) hs.1
  refine ⟨Int.emod_nonneg _ hp.ne', (Int.emod_lt_of_pos _ hp).trans_le ?_⟩
  rw [pow_add, pow_one]
  exact mul_le_mul_of_nonneg_left hs.2 (by decide)

/-- Convert a split-coordinate key to the integer vector interface of
the pairing tree. The input and output orderings need not coincide. -/
def vectorKey {n : ℕ} (b : G ≃+ IntegerAveraging.Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (j : ℕ)
    (v : IntegerAveraging.Vec n) : IntegerAveraging.Vec n :=
  fun i => pairKey e M j (b.symm v) (order i)

theorem vectorKey_eq_iff {n : ℕ} (b : G ≃+ IntegerAveraging.Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (j : ℕ) (x y : G) :
    vectorKey e M b order j (b x) = vectorKey e M b order j (b y) ↔
      x - y ∈ (level e M j).map (ParityLift.twice G) := by
  rw [← pairKey_eq_iff]
  unfold vectorKey
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (order.symm i),
    fun h => by rw [h]⟩

/-- The actual integer division in the tree is exact on the key event.
Only the right child needs an explicit membership hypothesis. -/
theorem midpoint_mem {n : ℕ} (b : G ≃+ IntegerAveraging.Vec n)
    (j : ℕ) {x y : G} (hy : y ∈ level e M (j+1))
    (hk : pairKey e M j x = pairKey e M j y) :
    let mid := b.symm (IntegerAveraging.midpoint (b x) (b y))
    mid ∈ level e M j ∧ x+y = mid+mid := by
  obtain ⟨z,hz,h⟩ := (pairKey_eq_iff e M j x y).mp hk
  change z+z = x-y at h
  have mid : b.symm (IntegerAveraging.midpoint (b x) (b y)) = z+y := by
    apply b.injective
    rw [AddEquiv.apply_symm_apply, map_add]
    funext i
    have hi := congrFun (congrArg b h) i
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply] at hi
    change (b x i + b y i) / 2 = b z i + b y i
    omega
  dsimp only
  rw [mid]
  refine ⟨(level e M j).add_mem hz (next_le e M j hy), ?_⟩
  calc
    x+y = (x-y) + (y+y) := by abel
    _ = _ := by rw [← h]; abel

/-- Direct input-output law for the vector implementation, without
assuming an exact division oracle or a midpoint witness. -/
theorem vector_midpoint {n : ℕ} (b : G ≃+ IntegerAveraging.Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (j : ℕ) (x y : IntegerAveraging.Vec n)
    (hy : b.symm y ∈ level e M (j+1))
    (hk : vectorKey e M b order j x = vectorKey e M b order j y) :
    b.symm (IntegerAveraging.midpoint x y) ∈ level e M j ∧
      x+y = IntegerAveraging.midpoint x y + IntegerAveraging.midpoint x y := by
  have h : pairKey e M j (b.symm x) = pairKey e M j (b.symm y) := by
    funext i
    simpa [vectorKey] using congrFun hk (order.symm i)
  obtain ⟨hm,he⟩ := midpoint_mem e M b j hy h
  refine ⟨by simpa using hm, ?_⟩
  simpa using congrArg b he

end Coordinates

section Auxiliary
variable {G : Type*} [AddCommGroup G] {m : ℕ}
    (e : G ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M : Maps (15*0) m)

/-- The auxiliary chain is constant even without any Gaussian hypothesis. -/
theorem level_aux (j : ℕ) : level e M j = ⊤ := by
  ext x
  rw [mem_level, iff_true_intro (AddSubgroup.mem_top x), iff_true]
  exact fun i => Fin.elim0 i

end Auxiliary

section Lattice
variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {d m : ℕ} (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)

/-- Reducing the integral shear gives the binary test used to select
the single exceptional set. -/
theorem upper_mod_two (x : L) (i : Fin (15*d)) :
    (upper e M x i : Bit) = test L e M x i := by
  simp [upper, test, splitDigits, Matrix.mulVec, dotProduct]

/-- Correct the upper coordinates by twice an integral vector.
The new sheared upper coordinates vanish, so the *same* correction
works at every depth, with the entire suffix unchanged. -/
theorem correct {x : L} (hx : x ∈ (test L e M).ker) :
    ∃ z : Fin (15*d) → ℤ,
      (∀ j, x - (axial e z + axial e z) ∈ level e M j) ∧
      ∀ k : Fin m, e (x - (axial e z + axial e z)) (.inr k) = e x (.inr k) := by
  have hd (i : Fin (15*d)) : (2:ℤ) ∣ upper e M x i := by
    have h : (upper e M x i : Bit) = 0 := by
      rw [upper_mod_two, AddMonoidHom.mem_ker.mp hx, Pi.zero_apply]
    simpa only [Nat.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose z hz using hd
  refine ⟨z, ?_, ?_⟩
  · intro j
    apply (mem_level e M j _).mpr
    intro i
    rw [map_sub, map_add, upper_axial, Pi.sub_apply, Pi.add_apply, hz i, two_mul, sub_self]
    exact dvd_zero _
  · intro k
    simp [axial]

theorem ker_le_parity (j : ℕ) : (test L e M).ker ≤ parity (level e M j) := by
  intro x hx
  obtain ⟨z, hz, _⟩ := correct L e M hx
  exact (mem_parity _ _).mpr ⟨⟨_, hz j⟩, axial e z, (sub_add_cancel _ _).symm⟩

open scoped Classical in
/-- A violation at even a single step, shift, or admissible width makes
the chosen matrix fail. This finite event on matrices is used only
in the probability analysis. -/
noncomputable def failures (s : ℝ) : Finset (Maps (15*d) m) :=
  Finset.univ.filter fun A => ∃ (j : ℕ) (w : ℝ), (2:ℝ)^((j-1)/3)*s ≤ w ∧
    ∃ y : E, ¬ ((1-defect d)^((j+2)/3) * shifted L w y ≤
      (level e A j).index * shifted ((level e A j).map L.subtype) w y ∧
      ((level e A j).index:ℝ) * shifted ((level e A j).map L.subtype) w y ≤
        (1+defect d)^((j+2)/3) * shifted L w y)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]
    {s : ℝ}

/-- Every step of the actual circular chain, for every shift and every
admissible width, uses just one good binary shear. -/
theorem simultaneous (hs : 0 < s) (good : M ∉ bad L e s (defect d))
    (j : ℕ) {w : ℝ} (hw : (2:ℝ)^((j-1)/3)*s ≤ w) (y : E) :
    (1-defect d)^((j+2)/3) * shifted L w y ≤
      (level e M j).index * shifted ((level e M j).map L.subtype) w y ∧
    ((level e M j).index:ℝ) * shifted ((level e M j).map L.subtype) w y ≤
      (1+defect d)^((j+2)/3) * shifted L w y :=
  ParityLift.simultaneous L e hs good j (level e M j)
    (deep e M j) (ker_le_parity L e M j) hw y

/-- The failure probability for the circular chain itself, with no
factor for the number of levels. -/
theorem failure_fraction (hs : 0 < s) (h : 16*(d:ℝ) ≤ logRatio L s) :
    ((failures L e s).card:ℝ) / Fintype.card (Maps (15*d) m) ≤ defect d := by
  classical
  have sub : failures L e s ⊆ bad L e s (defect d) := by
    intro A hA
    obtain ⟨j,w,hw,y,hfail⟩ := (Finset.mem_filter.mp hA).2
    exact by_contra fun good => hfail (simultaneous L e A hs good j hw y)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
    (Nat.cast_nonneg _)).trans (exceptional_fraction L e hs h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- On the auxiliary lattice no width restriction, exceptional set
or approximation factor is needed. -/
theorem exact_aux (e₀ : L ≃+ ((Fin (15*0) ⊕ Fin m) → ℤ)) (M₀ : Maps (15*0) m)
    (j : ℕ) (w : ℝ) (y : E) :
    ((level e₀ M₀ j).index:ℝ) * shifted ((level e₀ M₀ j).map L.subtype) w y =
      shifted L w y := by
  rw [level_aux, AddSubgroup.index_top, AddSubgroup.map_top, AddSubgroup.range_subtype,
    Nat.cast_one, one_mul]

end Lattice
end CVP.CircleKeys
