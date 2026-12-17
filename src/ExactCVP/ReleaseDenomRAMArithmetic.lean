import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseInput
import ExactCVP.ReleaseOutStream
import ExactCVP.ReleaseEdge

/-!
# Exact product and signed scaling

The two stored words need not be coprime. A slot pays the larger of its two
magnitude widths. In the scaled numerator its numerator replaces its own
denominator, so that the same sum pays for the output and all products.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits)

/-- A physical pair, allowing even unreduced fractions. -/
structure Pair where
  num : ℤ
  den : ℕ
  pos : 0 < den

def ofRat (x : ℚ) : Pair := ⟨x.num, x.den, x.den_pos⟩

variable {l w : ℕ} {q : Fin l → Pair}

/-- Reference product in flat memory order, including the empty product. -/
def product (q : Fin l → Pair) : ℕ :=
  (List.ofFn fun i => (q i).den).foldr (· * ·) 1

def scaled (q : Fin l → Pair) (i : Fin l) : ℤ :=
  (q i).num * ↑(product q / (q i).den)

def Fits (w : ℕ) (q : Fin l → Pair) : Prop :=
  ∀ i, bits (q i).num ≤ w ∧ (q i).den.size ≤ w

def weight (x : Pair) : ℕ := max (bits x.num) x.den.size

/-- A single bit suffices for the empty accumulator. -/
noncomputable def payload (q : Fin l → Pair) : ℕ := max 1 (∑ i, weight (q i))

def workBits (l w : ℕ) : ℕ := max 1 (l*w)

theorem payload_le (fit : Fits w q) : payload q ≤ workBits l w := by
  apply max_le_max le_rfl
  calc
    _ ≤ ∑ _i : Fin l, w := Finset.sum_le_sum fun i _ => max_le (fit i).1 (fit i).2
    _ = _ := by simp

theorem weight_le (q : Fin l → Pair) (i : Fin l) : weight (q i) ≤ payload q :=
  (Finset.single_le_sum (f := fun j => weight (q j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (le_max_right ..)

theorem pair_bits (q : Fin l → Pair) (i : Fin l) :
    bits (q i).num ≤ payload q ∧ bits ((q i).den : ℤ) ≤ payload q :=
  max_le_iff.mp (weight_le q i)

theorem product_eq (q : Fin l → Pair) : product q = ∏ i, (q i).den := by
  rw [product, ← List.prod_eq_foldr, List.prod_ofFn]

theorem product_pos (q : Fin l → Pair) : 0 < product q := by
  rw [product_eq]
  exact Finset.prod_pos fun i _ => (q i).pos

theorem divides (q : Fin l → Pair) (i : Fin l) : (q i).den ∣ product q := by
  rw [product_eq]
  exact Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)

theorem div_exact (q : Fin l → Pair) (i : Fin l) :
    (q i).den * (product q / (q i).den) = product q :=
  Nat.mul_div_cancel' (divides q i)

theorem quotient_eq (q : Fin l → Pair) (i : Fin l) :
    product q / (q i).den = ∏ j ∈ Finset.univ.erase i, (q j).den := by
  apply Nat.eq_of_mul_eq_mul_left (q i).pos
  rw [div_exact, product_eq]
  exact (Finset.mul_prod_erase _ (fun j => (q j).den) (Finset.mem_univ i)).symm

theorem scaled_exact (q : Fin l → Pair) (i : Fin l) :
    scaled q i * (q i).den = (q i).num * (product q : ℤ) := by
  rw [scaled, mul_assoc, ← Nat.cast_mul, Nat.mul_comm, div_exact]

/-- The accumulator after the indices greater than or equal to k. -/
noncomputable def suffix (q : Fin l → Pair) (k : ℕ) : ℕ :=
  ∏ i : Fin l with k ≤ i.val, (q i).den

theorem suffix_start (q : Fin l → Pair) : suffix q l = 1 := by
  simp [suffix, Nat.not_le_of_gt (Fin.isLt _)]

theorem suffix_end (q : Fin l → Pair) : suffix q 0 = product q := by
  simp [suffix, product_eq]

theorem suffix_step (q : Fin l → Pair) (i : Fin l) :
    suffix q i.val = (q i).den * suffix q (i.val + 1) := by
  let t := Finset.univ.filter fun j : Fin l => i.val + 1 ≤ j.val
  have cut : (Finset.univ.filter fun j : Fin l => i.val ≤ j.val) = insert i t := by
    ext j
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold suffix
  rw [cut, Finset.prod_insert (by simp [t])]

theorem product_bits (q : Fin l → Pair) : bits (product q : ℤ) ≤ payload q := by
  change (product q).size ≤ _
  rcases l with _ | l
  · rw [product_eq]
    simp [payload]
  · apply Nat.size_le.mpr
    rw [product_eq]
    calc
      _ < ∏ i, 2 ^ weight (q i) :=
        Finset.prod_lt_prod_of_nonempty₀ (fun i _ => (q i).pos)
          (fun i _ => Nat.size_le.mp (le_max_right ..)) Finset.univ_nonempty
      _ = 2 ^ (∑ i, weight (q i)) := (Finset.prod_pow_eq_pow_sum ..)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_right ..)

theorem suffix_bits (q : Fin l → Pair) (k : ℕ) : bits (suffix q k : ℤ) ≤ payload q := by
  have sub : suffix q k ≤ product q := by
    rw [product_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun _ _ => Nat.zero_le _) (fun i _ _ => (q i).pos)
  exact (Nat.size_le_size sub).trans (product_bits q)

theorem quotient_bits (q : Fin l → Pair) (i : Fin l) :
    bits ((product q : ℤ) / (q i).den) ≤ payload q := by
  rw [← Int.natCast_ediv]
  exact (Nat.size_le_size (Nat.div_le_self ..)).trans (product_bits q)

/-- Replacing one factor keeps the bound tight even for a single slot. -/
theorem scaled_bits (q : Fin l → Pair) (i : Fin l) : bits (scaled q i) ≤ payload q := by
  apply Nat.size_le.mpr
  rw [scaled, Int.natAbs_mul, Int.natAbs_natCast, quotient_eq]
  let t := Finset.univ.erase i
  have rest : (∏ j ∈ t, (q j).den) ≤ 2 ^ (∑ j ∈ t, weight (q j)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => (Nat.size_le.mp
      (show (q j).den.size ≤ weight (q j) from le_max_right ..)).le)
  calc
    _ ≤ (q i).num.natAbs * 2 ^ (∑ j ∈ t, weight (q j)) := Nat.mul_le_mul_left _ rest
    _ < 2 ^ weight (q i) * 2 ^ (∑ j ∈ t, weight (q j)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp (le_max_left ..)) (by positivity)
    _ = 2 ^ (∑ j, weight (q j)) := by
      rw [← pow_add, Finset.add_sum_erase _ (fun j => weight (q j)) (Finset.mem_univ i)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_right ..)

#print axioms product
#print axioms scaled
#print axioms product_bits
#print axioms scaled_bits
#print axioms scaled_exact

end CVPRelease.DenomRAM
