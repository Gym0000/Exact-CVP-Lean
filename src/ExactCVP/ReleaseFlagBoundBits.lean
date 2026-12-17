import ExactCVP.ReleaseFlagBoundGeometry

/-!
# Original denominators and bit budgets

The carried integer change suffices to preserve divisibility by any
original common denominator. Unimodularity also preserves the least
common denominator exactly. Only the original wire is charged for the
coordinates in the accumulated change matrix.
-/

namespace CVPRelease.FlagBound

open Spec Spine CVPBase CVPBase.Distance
open FlagStep (Changes run)
open LinftySVP.Algorithm (bits)

variable {m n d B D : ℕ} {A : Basis m n} {cs : Changes n}

/-- Sums use a least common multiple, so repeated summands do not
introduce repeated factors of the common denominator. -/
theorem sum_den_dvd {f : Fin n → ℚ} (hf : ∀ i, (f i).den ∣ D) (s : Finset (Fin n)) :
    (∑ i ∈ s, f i).den ∣ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hf i) ih)

/-- Right multiplication by any integral rectangular matrix preserves
all the original common denominators. -/
theorem mul_den_dvd (C : Matrix (Fin n) (Fin d) ℤ) (hd : ∀ r j, (A r j).den ∣ D) :
    (A * C.map (Int.castRingHom ℚ)).den ∣ D := by
  apply Matrix.den_dvd_iff.mpr
  intro r j
  rw [Matrix.mul_apply]
  apply sum_den_dvd
  intro i
  apply (Rat.mul_den_dvd _ _).trans
  change (A r i).den * (C i j : ℚ).den ∣ D
  rw [Rat.den_intCast, mul_one]
  exact hd r i

/-- Even a transcript of arbitrary singular changes cannot enlarge D. -/
theorem run_den_dvd (A : Basis m n) (cs : Changes n) (k : ℕ)
    (hd : ∀ r j, (A r j).den ∣ D) : (run A cs k).basis.den ∣ D := by
  rw [FlagStep.run_coordinates]
  exact mul_den_dvd _ hd

theorem entry_den_dvd (A : Basis m n) (cs : Changes n) (k : ℕ) (r : Fin m) (j : Fin n) :
    ((run A cs k).basis r j).den ∣ denominator A 0 :=
  Matrix.den_dvd_iff.mp (run_den_dvd A cs k (entry_dvd A 0)) r j

/-- For accepted pivots the lattice also gives the reverse divisibility. -/
theorem Accepted.den_eq (h : Accepted A cs) (k : ℕ) : (run A cs k).basis.den = A.den := by
  refine Nat.dvd_antisymm (run_den_dvd A cs k (Matrix.den_dvd_iff.mp dvd_rfl)) ?_
  have same : columnLattice (run A cs k).basis = columnLattice A := by
    rw [FlagStep.run_coordinates]
    exact columnLattice_mul_unimodular _ (FlagStep.run_unimodular A cs fun j _ => h.det j)
  obtain ⟨C, he⟩ := (columnLattice_le_iff_exists_matrix _ _).mp same.ge
  exact (congrArg Matrix.den he).dvd.trans (mul_den_dvd C (Matrix.den_dvd_iff.mp dvd_rfl))

theorem denominator_le (ha : ∀ r j, Fits B (A r j)) :
    denominator A 0 ≤ 2 ^ (n * (m * B)) := by
  apply (ShortBits.denominator_le A).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [ShortBits.denBits_eq]
  have col (j : Fin n) : ∑ r, (A r j).den.size ≤ m * B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => B)
      (fun r _ => (ha r j).size.2)
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => m * B)
    (fun j _ => col j)

/-- With any size bound on the common denominator, the dyadic entry
bound pays for all remaining numerator bits. -/
theorem fits_of_abs_den {x : ℚ} {u v : ℕ} (hx : |x| ≤ 2 ^ u) (hd : x.den ≤ 2 ^ v) :
    Fits (v + u + 1) x := by
  have hnum : x.num.natAbs ≤ 2 ^ (v + u) := by
    have hq : |(x.num : ℚ)| ≤ 2 ^ (v + u) := by
      rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast, mul_comm, pow_add]
      exact mul_le_mul (by exact_mod_cast hd) hx (abs_nonneg _) (by positivity)
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at hq
    exact_mod_cast hq
  exact ⟨hnum.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),
    hd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

/-- A cubic bound for the two fields of each rational stage entry. -/
def basisBits (m n B : ℕ) : ℕ := n * (m * B) + radius m n B + 1

/-- Half the signed wire budget, including the dimension header. -/
def halfWire (m n b : ℕ) : ℕ := m + n + 2 + m * (n * (2 * b + 2))

/-- The complete rectangular SVP encoding, including all delimiters. -/
def wireBits (m n b : ℕ) : ℕ := 2 * halfWire m n b

/-- Magnitude bits for each word of the accumulated integer change. -/
def changeBits (m n B : ℕ) : ℕ := halfWire m n B + radius m n B

theorem Accepted.basis_fits (h : Accepted A cs) (ha : ∀ r j, Fits B (A r j))
    (k : ℕ) (r : Fin m) (j : Fin n) :
    Fits (basisBits m n B) ((run A cs k).basis r j) :=
  fits_of_abs_den (h.entry_abs ha k r j)
    ((Nat.le_of_dvd (denominator_pos A 0) (entry_den_dvd A cs k r j)).trans
      (denominator_le ha))

/-- The budget can use a larger rank, for example the rank before a cut. -/
theorem wire_le {Q : Basis m d} (hd : d ≤ n) (hq : ∀ r j, Fits B (Q r j)) :
    (svpBits Q).length ≤ wireBits m n B := by
  have row (r : Fin m) : ∑ j, Wire.fractionLength (Q r j) ≤ n * (4 * B + 4) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
    have field (j : Fin d) : Wire.fractionLength (Q r j) ≤ 4 * B + 4 := by
      rw [Wire.fractionLength_eq]
      have := (hq r j).size
      omega
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 4 * B + 4)
      (fun j _ => field j)
  have payload : (∑ r, ∑ j, Wire.fractionLength (Q r j)) ≤ m * (n * (4 * B + 4)) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => n * (4 * B + 4))
      (fun r _ => row r)
  rw [Wire.svpBits_length]
  have hsize (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  calc
    _ ≤ 2 * (m + n) + 4 + m * (n * (4 * B + 4)) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add (hsize m) ((hsize d).trans hd))) _) payload
    _ = _ := by unfold wireBits halfWire; ring

theorem halfWire_le {Q : Basis m d} (hd : d ≤ n) (hq : ∀ r j, Fits B (Q r j)) :
    (svpBits Q).length / 2 ≤ halfWire m n B := by
  have h := wire_le hd hq
  unfold wireBits at h
  omega

theorem Accepted.change_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (k : ℕ) (i j : Fin n) :
    bits ((run A cs k).change i j) ≤ changeBits m n B :=
  (h.change_size hA ha k i j).trans (Nat.add_le_add_right (halfWire_le le_rfl ha) _)

/-- Aggregate size of all signed fields of an integer matrix. -/
def signedLength (C : Tiny.Change n) : ℕ :=
  ShortBits.sumNat fun i => ShortBits.sumNat fun j => 2 * ShortBits.width (C i j).natAbs + 2

theorem signedLength_eq (C : Tiny.Change n) :
    signedLength C = ∑ i, ∑ j, (2 * (C i j).natAbs.size + 2) := by
  simp only [signedLength, ShortBits.sumNat_eq, ShortBits.width_eq]

/-- This is the actual row-major signed encoding, without a dimension header. -/
theorem signedLength_wire (C : Tiny.Change n) :
    (CVPBase.Encoding.encode (rows C)).length = signedLength C := by
  have aux {d : ℕ} (M : Fin d → Fin n → ℤ) :
      (CVPBase.Encoding.encode (rows M)).length =
        ∑ i, ∑ j, (2 * (M i j).natAbs.size + 2) := by
    induction d with
    | zero => simp [rows, Wire.encode_length]
    | succ d ih =>
      rw [Wire.rows_succ, Wire.encode_length_append, ih, Wire.encode_length, List.map_ofFn,
        List.sum_ofFn, Fin.sum_univ_succ]
      rfl
  rw [signedLength_eq]
  exact aux C

theorem signedLength_le {C : Tiny.Change d} (hd : d ≤ n) (hC : ∀ i j, bits (C i j) ≤ B) :
    signedLength C ≤ n * (n * (2 * B + 2)) := by
  rw [signedLength_eq]
  change ∀ i j, (C i j).natAbs.size ≤ B at hC
  have row (i : Fin d) : ∑ j, (2 * (C i j).natAbs.size + 2) ≤ d * (2 * B + 2) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 2 * B + 2)
      (fun j _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hC i j)) 2)
  refine le_trans ?_ (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ hd))
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => d * (2 * B + 2))
    (fun i _ => row i)

#print axioms radius
#print axioms basisBits
#print axioms halfWire
#print axioms wireBits
#print axioms changeBits
#print axioms signedLength

end CVPRelease.FlagBound
