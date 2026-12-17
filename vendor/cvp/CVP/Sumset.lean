module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel

/-!
# Growth of the shorter table in the dense CVP branch

The two-step argument uses the Plünnecke–Petridis inequality of Mathlib.
The map `(x,y) ↦ x + 2 • y` recovers `x` by its parity class in a common
translate and recovers `y` by cancellation of doubling on the lattice.
Cardinalities count distinct points after deduplication.
-/

@[expose] public section

namespace CVP.Sumset

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] {L : AddSubgroup G} {t : G} {V : Finset G}

/-- All entries belong to a common translate of `L`, with at most one
entry in each translate of `2L`. The origin of the translate is arbitrary. -/
structure ParityTable (L : AddSubgroup G) (t : G) (V : Finset G) : Prop where
  translated : ∀ x ∈ V, x - t ∈ L
  separated : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ L, x - y = 2 • z → x = y

/-- Only differences of two entries need cancellation of doubling. -/
def NoTwoTorsion (L : AddSubgroup G) : Prop :=
  ∀ z ∈ L, 2 • z = 0 → z = 0

theorem noTwoTorsion_of_torsionFree [IsAddTorsionFree G] (L : AddSubgroup G) :
    NoTwoTorsion L :=
  fun _ _ h => two_nsmul_eq_zero.mp h

theorem ParityTable.pair_injective (hV : ParityTable L t V) (hL : NoTwoTorsion L) :
    Set.InjOn (fun p : G × G => p.1 + 2 • p.2) ↑(V ×ˢ V) := by
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  obtain ⟨hx', hy'⟩ := mem_product.mp hxy'
  change x + 2 • y = x' + 2 • y' at heq
  have hd : y' - y ∈ L := by
    simpa only [sub_sub_sub_cancel_right] using
      L.sub_mem (hV.translated y' hy') (hV.translated y hy)
  have eq : x - x' = 2 • (y' - y) := by
    calc
      x - x' = (x + 2 • y) - (x' + 2 • y) := (add_sub_add_right_eq_sub ..).symm
      _ = 2 • (y' - y) := by rw [heq]; abel
  have ex := hV.separated x hx x' hx' _ hd eq
  have ey : y' - y = 0 := hL _ hd (eq.symm.trans (sub_eq_zero.mpr ex))
  exact Prod.ext ex (sub_eq_zero.mp ey).symm

variable [DecidableEq G]

/-- Choose the nonempty subset with minimum expansion against the *whole*
table. The comparison is cross-multiplied over the naturals and includes
the empty test subset required by Petridis' lemma. -/
private theorem min_expansion (hne : V.Nonempty) :
    ∃ Z ⊆ V, Z.Nonempty ∧ ∀ A ⊆ V, #(Z + V) * #A ≤ #(A + V) * #Z := by
  have hv : V ∈ V.powerset.erase ∅ :=
    mem_erase_of_ne_of_mem hne.ne_empty (mem_powerset_self V)
  obtain ⟨Z, hz, minimum⟩ :=
    exists_min_image (V.powerset.erase ∅) (fun A => (#(A + V) : ℚ) / #A) ⟨V, hv⟩
  rw [mem_erase, mem_powerset, ← nonempty_iff_ne_empty] at hz
  refine ⟨Z, hz.2, hz.1, ?_⟩
  intro A ha
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  have hzpos : (0 : ℚ) < #Z := Nat.cast_pos.mpr hz.1.card_pos
  have hapos : (0 : ℚ) < #A := Nat.cast_pos.mpr hA.card_pos
  exact_mod_cast (div_le_div_iff₀ hzpos hapos).mp
    (minimum A (mem_erase_of_ne_of_mem hA.ne_empty (mem_powerset.mpr ha)))

/-- Two-step growth with the injection separated from the group geometry.
No division by a cardinality is needed in the empty case. -/
theorem cube_le_sumset_sq_of_injective
    (inj : Set.InjOn (fun p : G × G => p.1 + 2 • p.2) ↑(V ×ˢ V)) :
    #V ^ 3 ≤ #(V + V) ^ 2 := by
  obtain rfl | hne := V.eq_empty_or_nonempty
  · simp
  obtain ⟨Z, hz, hneZ, hmin⟩ := min_expansion hne
  have lower : #Z * #V ≤ #(Z + V + V) := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p : G × G => p.1 + 2 • p.2) ?_ (inj.mono ?_)
    · intro p hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      change p.1 + 2 • p.2 ∈ Z + V + V
      rw [two_nsmul, ← add_assoc]
      exact add_mem_add (add_mem_add hx hy) hy
    · exact fun _ hp => product_subset_product hz (Subset.refl V) hp
  have upper := pluennecke_petridis_inequality_add (A := Z) (B := V) V
    (fun A ha => hmin A (ha.trans hz))
  rw [add_comm V Z] at upper
  have combined := (Nat.mul_le_mul_right #Z lower).trans upper
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 2) hneZ.card_pos)
  calc
    #V ^ 3 * #Z ^ 2 = #Z * #V * #Z * #V ^ 2 := by ring
    _ ≤ #(Z + V) * #(Z + V) * #V ^ 2 := Nat.mul_le_mul_right _ combined
    _ = (#(Z + V) * #V) ^ 2 := by ring
    _ ≤ (#(V + V) * #Z) ^ 2 := Nat.pow_le_pow_left (hmin V (Subset.refl V)) _
    _ = #(V + V) ^ 2 * #Z ^ 2 := mul_pow _ _ _

/-- The shorter table has sumset size at least its size to the power 3/2. -/
theorem ParityTable.cube_le_sumset_sq (hV : ParityTable L t V) (hL : NoTwoTorsion L) :
    #V ^ 3 ≤ #(V + V) ^ 2 :=
  cube_le_sumset_sq_of_injective (hV.pair_injective hL)

/-- Eliminate the short sumset in a product bound such as (10) with
`r = 2`. The factor `W` may be the size of either long sum or difference set. -/
theorem ParityTable.eliminate_sumset (hV : ParityTable L t V) (hL : NoTwoTorsion L)
    {W K : ℕ} (hcount : W * #(V + V) ≤ K) :
    W ^ 2 * #V ^ 3 ≤ K ^ 2 := by
  calc
    _ ≤ W ^ 2 * #(V + V) ^ 2 := Nat.mul_le_mul_left _ (hV.cube_le_sumset_sq hL)
    _ = (W * #(V + V)) ^ 2 := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left hcount 2

private theorem product_bound {u v W n d : ℕ} (horder : v ≤ u)
    (hlarge : 2 ^ n ≤ u * v * 2 ^ d)
    (hcount : W ^ 2 * v ^ 3 ≤ (3 ^ n * (2 ^ d) ^ 2) ^ 2) :
    W ^ 4 * (2 ^ n) ^ 7 ≤ u ^ 8 * ((3 ^ n) ^ 4 * (2 ^ d) ^ 15) := by
  calc
    _ ≤ W ^ 4 * (u * v * 2 ^ d) ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge 7)
    _ = (W ^ 2 * v ^ 3) ^ 2 * (u ^ 7 * v) * (2 ^ d) ^ 7 := by ring
    _ ≤ ((3 ^ n * (2 ^ d) ^ 2) ^ 2) ^ 2 * (u ^ 7 * u) * (2 ^ d) ^ 7 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left hcount 2) (Nat.mul_le_mul_left _ horder))
    _ = _ := by ring

set_option exponentiation.threshold 320 in
/-- The rational comparison `3^200 ≤ 2^317` leaves room for the factor
`F^15` after taking fourth powers, where `F = 2^d`. -/
private theorem compare_exponents {n d : ℕ} (hd : 750 * d ≤ n) :
    ((3 ^ n) ^ 4 * (2 ^ d) ^ 15) ^ 50 ≤ (2 ^ n) ^ 318 := by
  have three : (3 ^ n) ^ 200 ≤ (2 ^ n) ^ 317 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, Nat.mul_comm n 317, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ^ 200 ≤ 2 ^ 317) n
  have slack : (2 ^ d) ^ 750 ≤ 2 ^ n := by
    rw [← pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) hd
  calc
    _ = (3 ^ n) ^ 200 * (2 ^ d) ^ 750 := by
      rw [mul_pow, ← pow_mul (3 ^ n), ← pow_mul (2 ^ d)]
    _ ≤ (2 ^ n) ^ 317 * 2 ^ n := Nat.mul_le_mul three slack
    _ = (2 ^ n) ^ 318 := (pow_succ _ 317).symm

/-- Dense-branch saving `W / |U|² ≤ 2^(-4n/25)` in natural numbers.
The hypothesis on `d` holds in particular for `d ≤ n / 100000`.
The two order hypotheses are the long/short sorting and entry into the
large-product branch, respectively. -/
theorem ParityTable.dense_saving (hV : ParityTable L t V) (hL : NoTwoTorsion L)
    {U : Finset G} {W n d : ℕ} (hd : 750 * d ≤ n)
    (horder : #V ≤ #U) (hlarge : 2 ^ n ≤ #U * #V * 2 ^ d)
    (hcount : W * #(V + V) ≤ 3 ^ n * (2 ^ d) ^ 2) :
    W ^ 25 * 2 ^ (4 * n) ≤ #U ^ 50 := by
  have bd := product_bound horder hlarge (hV.eliminate_sumset hL hcount)
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 ^ n) ^ 318)
  rw [Nat.mul_comm 4 n, pow_mul]
  calc
    _ = (W ^ 4 * (2 ^ n) ^ 7) ^ 50 := by ring
    _ ≤ (#U ^ 8 * ((3 ^ n) ^ 4 * (2 ^ d) ^ 15)) ^ 50 :=
      Nat.pow_le_pow_left bd 50
    _ = (#U ^ 8) ^ 50 * ((3 ^ n) ^ 4 * (2 ^ d) ^ 15) ^ 50 := mul_pow ..
    _ ≤ (#U ^ 8) ^ 50 * (2 ^ n) ^ 318 := Nat.mul_le_mul_left _ (compare_exponents hd)
    _ = _ := by ring

/-- Combining the two signs gives the perimeter bound used in the
rectangle search, again without division or fractional powers. -/
theorem ParityTable.perimeter (hV : ParityTable L t V) (hL : NoTwoTorsion L)
    {U : Finset G} {n d : ℕ} (hd : 750 * d ≤ n)
    (horder : #V ≤ #U) (hlarge : 2 ^ n ≤ #U * #V * 2 ^ d)
    (hsum : #(U + U) * #(V + V) ≤ 3 ^ n * (2 ^ d) ^ 2)
    (hdiff : #(U - U) * #(V + V) ≤ 3 ^ n * (2 ^ d) ^ 2) :
    (#(U + U) + #(U - U)) ^ 25 * 2 ^ (4 * n) ≤ (2 * #U ^ 2) ^ 25 := by
  let W := max #(U + U) #(U - U)
  have hW : W * #(V + V) ≤ 3 ^ n * (2 ^ d) ^ 2 := by
    unfold W
    rcases le_total #(U + U) #(U - U) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hw := hV.dense_saving hL hd horder hlarge hW
  have hle : #(U + U) + #(U - U) ≤ 2 * W := by
    rw [two_mul]
    exact Nat.add_le_add (le_max_left ..) (le_max_right ..)
  calc
    _ ≤ (2 * W) ^ 25 * 2 ^ (4 * n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _)
    _ = 2 ^ 25 * (W ^ 25 * 2 ^ (4 * n)) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ 25 * #U ^ 50 := Nat.mul_le_mul_left _ hw
    _ = (2 * #U ^ 2) ^ 25 := by rw [mul_pow, ← pow_mul]

end CVP.Sumset
