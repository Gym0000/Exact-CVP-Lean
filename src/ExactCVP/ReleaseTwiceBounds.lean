import ExactCVP.ReleaseTwiceTables

/-!
# Uniform magnitude widths from the CVP wire

Use the actual input bit length, even for a rectangle with no rows. A
bound on the source coefficients includes the fixed shift. No bound here
involves the lengths of the candidate lists or the number of groups.
-/

namespace CVPRelease.Twice

open Spec CVPBase.Distance

variable {m n g k : ℕ} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ}

/-- A single copy of the input pays for the full common denominator. -/
theorem denominator_bits (B : Basis m n) (t : Fin m → ℚ) :
    (denominator B t).size ≤ (cvpBits B t).length := by
  have entry (q : ℚ) : q.den.size ≤ Wire.fractionLength q := by
    rw [Wire.fractionLength_eq]
    omega
  have matrix : (∑ i, ∑ j, (B i j).den.size) ≤ ∑ i, ∑ j, Wire.fractionLength (B i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry _
  have target : (∑ i, ((t i).den.size + 1)) ≤ ∑ i, Wire.fractionLength (t i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Wire.fractionLength_eq]
    omega
  refine (denominator_size B t).trans ?_
  simp only [← Nat.add_assoc, Finset.sum_add_distrib] at target ⊢
  rw [Wire.cvpBits_length]
  omega

/-- Magnitude bound for every digit, with no fixed sign convention. -/
def Fits {d : ℕ} (k : ℕ) (x : Coeff d) : Prop := ∀ i, (x i).natAbs.size ≤ k

private theorem add_size {x y : ℤ} (hx : x.natAbs.size ≤ k) (hy : y.natAbs.size ≤ k) :
    (x + y).natAbs.size ≤ k + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.size_le.mp hx
  have := Nat.size_le.mp hy
  have := Int.natAbs_add_le x y
  omega

private theorem sub_size {x y : ℤ} (hx : x.natAbs.size ≤ k) (hy : y.natAbs.size ≤ k) :
    (x - y).natAbs.size ≤ k + 1 := by
  rw [sub_eq_add_neg]
  exact add_size hx (by rwa [Int.natAbs_neg])

private theorem three_size {x y z : ℤ} (hx : x.natAbs.size ≤ k) (hy : y.natAbs.size ≤ k)
    (hz : z.natAbs.size ≤ k) : (x + y + z).natAbs.size ≤ k + 2 :=
  add_size (add_size hx hy) (Nat.le_succ_of_le hz)

namespace Cleared

/-- Bounds on the shared preprocessing result. -/
structure Bounded (C : Cleared m n) (g : ℕ) : Prop where
  matrix : ∀ i j, (C.matrix i j).natAbs.size ≤ g
  first : Fits g C.first
  second : Fits g C.second

variable {C : Cleared m n} {h a a' c c' b : Coeff n}

theorem image_size (hc : C.Bounded g) {x : Coeff n} (hx : Fits k x) :
    Fits (n.size + (g + k)) (C.image x) := by
  intro i
  rw [image_eq]
  exact sum_size _ fun j => (mul_size ..).trans (Nat.add_le_add (hc.matrix i j) (hx j))

theorem W'_size (hc : C.Bounded g) (hh : Fits k h) (ha : Fits k a) (ha' : Fits k a') :
    Fits (n.size + (g + (k + 2)) + 1) (C.W' h a a') := by
  intro i
  apply sub_size
  · exact image_size hc (fun j => three_size (ha j) (ha' j) (hh j)) i
  · rw [two_mul]
    exact (add_size (hc.first i) (hc.first i)).trans (by omega)

theorem Z'_size (hc : C.Bounded g) (hc₁ : Fits k c) (hc₂ : Fits k c') :
    Fits (n.size + (g + (k + 1))) (C.Z' c c') :=
  image_size hc fun j => sub_size (hc₁ j) (hc₂ j)

theorem V'_size (hc : C.Bounded g) (hh : Fits k h) (hb : Fits k b) :
    Fits (n.size + (g + (k + 2)) + 1) (C.V' h b) := by
  intro i
  apply sub_size
  · refine image_size hc (x := fun j => 2 * b j + h j) (fun j => ?_) i
    simp only [two_mul]
    exact three_size (hb j) (hb j) (hh j)
  · rw [two_mul]
    exact (add_size (hc.second i) (hc.second i)).trans (by omega)

end Cleared

theorem prepare_size (B : Basis m n) (p : Placement t t₁ t₂) :
    (prepare B t t₁ t₂).Bounded (2 * (cvpBits B t).length) := by
  have hd := denominator_bits B t
  have bounds := Wire.cvpBits_bounds B t
  have single (s : Fin m → ℚ) (hs : s = t ∨ s = 0) :
      Fits (2 * (cvpBits B t).length) (fun i => clear (denominator B t) (s i)) := by
    intro i
    rcases hs with rfl | rfl
    · exact (clear_size ..).trans (by have := (bounds.target i).1; omega)
    · simp [clear]
  simp only [prepare, inputDen_eq]
  refine ⟨fun i j => (clear_size ..).trans (by have := (bounds.matrix i j).1; omega),
    single _ ?_, single _ ?_⟩ <;> rcases p with p | p <;> simp [p]

/-- The recovered coefficient has at most two extra magnitude bits. -/
theorem recover_size {h a a' c c' b : Coeff n} (hh : Fits k h) (ha : Fits k a)
    (ha' : Fits k a') (hc : Fits k c) (hc' : Fits k c') (hb : Fits k b) :
    Fits (k + 2) (recover h a a' c c' b) := by
  intro j
  apply Nat.size_le.mpr
  rw [pow_succ, pow_succ]
  have := Nat.size_le.mp (hh j)
  have := Nat.size_le.mp (ha j)
  have := Nat.size_le.mp (ha' j)
  have := Nat.size_le.mp (hc j)
  have := Nat.size_le.mp (hc' j)
  have := Nat.size_le.mp (hb j)
  unfold recover half
  omega

namespace Tables

variable {u v w : ℕ} (R : Tables n u v w) {h : Coeff n}

/-- A uniform bound on the source coefficients of an indexed rectangle. -/
structure SourceBits (k : ℕ) : Prop where
  mid : ∀ i, Fits k (R.midPair i).1 ∧ Fits k (R.midPair i).2
  diff : ∀ j, Fits k (R.diffPair j).1 ∧ Fits k (R.diffPair j).2
  other : ∀ l, Fits k (R.other l)

/-- Uniform magnitude widths of the three integer tables at the input scale. -/
theorem row_bits (B : Basis m n) (place : Placement t t₁ t₂) (hh : Fits k h)
    (hr : R.SourceBits k) :
    let C := prepare B t t₁ t₂
    let width := 3 * (cvpBits B t).length + k + 3
    (∀ i, Fits width (R.wRows C h i)) ∧
    (∀ j, Fits width (R.zRows C j)) ∧
    (∀ l, Fits width (R.vRows C h l)) := by
  have hg := prepare_size B place
  have hn := (Wire.cvpBits_dimension_sizes B t).2
  intro C width
  have le : n.size + (2 * (cvpBits B t).length + (k + 2)) + 1 ≤ width := by
    unfold width
    omega
  refine ⟨fun i r => ?_, fun j r => ?_, fun l r => ?_⟩
  · exact (Cleared.W'_size hg hh (hr.mid i).1 (hr.mid i).2 r).trans le
  · exact (Cleared.Z'_size hg (hr.diff j).1 (hr.diff j).2 r).trans (by omega)
  · exact (Cleared.V'_size hg hh (hr.other l) r).trans le

theorem decode_bits (hh : Fits k h) (hr : R.SourceBits k)
    (p : CVP.Checks.AVW.Vectors.TripleIndex u v w) : Fits (k + 2) (R.decode h p) :=
  recover_size hh (hr.mid p.1).1 (hr.mid p.1).2 (hr.diff p.2.1).1 (hr.diff p.2.1).2
    (hr.other p.2.2)

end Tables

#print axioms denominator_bits
#print axioms prepare_size
#print axioms recover_size
#print axioms Tables.row_bits
#print axioms Tables.decode_bits

end CVPRelease.Twice
