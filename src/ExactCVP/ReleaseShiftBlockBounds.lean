import ExactCVP.ReleaseShiftBlockCompare

/-! # Scalar specification, flat indices and magnitude bounds -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {N w d : ℕ} {A : HighBits.Edge N}

/-- The largest encoded word uses at most this many magnitude bits. -/
def edgeWidth (w N : ℕ) : ℕ := w + 3*(N.log2+1) + 2

theorem dim_size (N : ℕ) : N.size ≤ N.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self

/-- Digit coefficient is respectively N², N and one. -/
def digit (A : HighBits.Edge N) (d : ℕ) (i j : Fin N) : ℕ :=
  N^3 * (A i j - edgeMin A).toNat + i.val * d

theorem mem_entries_iff {α : Type} {f : Fin N → Fin N → α} {x : α} :
    x ∈ entries f ↔ ∃ i j, f i j = x := by
  constructor
  · intro h
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, eq⟩ := List.mem_map.mp h
    exact ⟨i, j, eq⟩
  · rintro ⟨i, j, rfl⟩
    exact entries_mem f i j

theorem min_attained (pos : 0 < N) (A : HighBits.Edge N) :
    ∃ i j, A i j = edgeMin A := by
  apply mem_entries_iff.mp
  unfold edgeMin
  cases h : (entries A).min? with
  | none =>
    have hh := entries_mem A ⟨0,pos⟩ ⟨0,pos⟩
    rw [List.min?_eq_none_iff.mp h] at hh
    contradiction
  | some a => exact (List.min?_eq_some_iff.mp h).1

theorem min_bits (pos : 0 < N) (fits : Edge.FitsTable w A) : bits (edgeMin A) ≤ w := by
  obtain ⟨i,j,h⟩ := min_attained pos A
  rw [← h]
  exact fits i j

theorem flat_iff {α : Type} {f : Fin N → Fin N → α} {P : α → Prop} :
    (∀ k : Fin (N*N), P (f k.divNat k.modNat)) ↔ ∀ i j, P (f i j) := by
  constructor
  · intro h i j
    have eq : ((finProdFinEquiv (i,j)).divNat, (finProdFinEquiv (i,j)).modNat) = (i,j) :=
      finProdFinEquiv.symm_apply_apply (i,j)
    have hi : (finProdFinEquiv (i,j)).divNat = i := congrArg Prod.fst eq
    have hj : (finProdFinEquiv (i,j)).modNat = j := congrArg Prod.snd eq
    simpa only [hi, hj] using h (finProdFinEquiv (i,j))
  · exact fun h k => h k.divNat k.modNat

theorem sq_bits (N : ℕ) : bits ((N : ℤ)*N) ≤ 2*N.size := by
  simpa only [Setup.bits_nat, two_mul] using bits_mul_bound (N : ℤ) N

theorem cube_bits (N : ℕ) : bits ((N^3 : ℕ) : ℤ) ≤ 3*N.size := by
  rw [pow_succ, pow_two, Nat.cast_mul, Nat.cast_mul]
  exact (bits_mul_bound ..).trans (by have := sq_bits N; rw [Setup.bits_nat]; omega)

theorem factor_bits (hd : d ≤ N*N) : bits (d : ℤ) ≤ 2*N.size := by
  have sq := sq_bits N
  rw [← Nat.cast_mul] at sq
  exact (Nat.size_le_size hd).trans sq

theorem digit_cast (A : HighBits.Edge N) (d : ℕ) (i j : Fin N) :
    (digit A d i j : ℤ) = ((N^3 : ℕ) : ℤ) * (A i j - edgeMin A) + i.val * (d : ℤ) := by
  rw [digit, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg
    (sub_nonneg.mpr (edgeMin_le A i j))]

/-- Includes the difference and both partial products before addition. -/
theorem partial_bits (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (i j : Fin N) :
    bits (A i j - edgeMin A) ≤ w+1 ∧
    bits (((N^3 : ℕ) : ℤ) * (A i j - edgeMin A)) ≤ 3*N.size + (w+1) ∧
    bits ((i.val : ℤ) * d) ≤ 3*N.size := by
  have delta := bits_sub_bound _ _ (fits i j) (min_bits (Nat.zero_lt_of_lt i.isLt) fits)
  refine ⟨delta, (bits_mul_bound ..).trans (Nat.add_le_add (cube_bits N) delta),
    (bits_mul_bound ..).trans ?_⟩
  have hi : bits (i.val : ℤ) ≤ N.size := Nat.size_le_size i.isLt.le
  have := factor_bits hd
  omega

theorem digit_bits (fits : Edge.FitsTable w A) (hd : d ≤ N*N) (i j : Fin N) :
    (digit A d i j).size ≤ edgeWidth w N := by
  change bits (digit A d i j : ℤ) ≤ _
  rw [digit_cast]
  obtain ⟨_, hl, hr⟩ := partial_bits fits hd i j
  exact (bits_add_bound _ _ hl (hr.trans (Nat.le_add_right ..))).trans (by have := dim_size N; unfold edgeWidth; omega)

/-- An upper bound for the list maximum is precisely a pointwise bound
on each of the three edge families. This also handles an empty list. -/
theorem highest_le_iff (x : Block N) (t : ℕ) :
    highest x ≤ t ↔ (∀ i j, x.ab i j ≤ t) ∧ (∀ i j, x.bc i j ≤ t) ∧
      (∀ i j, x.ca i j ≤ t) := by
  have bound (l : List ℕ) : l.max?.getD 0 ≤ t ↔ ∀ a ∈ l, a ≤ t := by
    cases e : l.max? with
    | none => simp [List.max?_eq_none_iff.mp e]
    | some a =>
      obtain ⟨ha, hb⟩ := List.max?_eq_some_iff.mp e
      exact ⟨fun h b hmem => (hb b hmem).trans h, fun h => h a ha⟩
  have single (f : Fin N → Fin N → ℕ) :
      (∀ a ∈ entries f, a ≤ t) ↔ ∀ i j, f i j ≤ t := by
    refine ⟨fun h i j => h _ (entries_mem f i j), ?_⟩
    intro h a ha
    obtain ⟨i,j,rfl⟩ := mem_entries_iff.mp ha
    exact h i j
  rw [highest, bound, List.forall_mem_append, List.forall_mem_append,
    single, single, single, and_assoc]

#print axioms digit_bits
#print axioms highest_le_iff

end CVPRelease.ShiftBlock
