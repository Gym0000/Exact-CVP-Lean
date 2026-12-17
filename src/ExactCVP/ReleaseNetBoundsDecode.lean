import ExactCVP.ReleaseNetBoundsCall

/-!
# All intermediate words of the signed pullback

A row can be accumulated in either order. Its extra width is bounded by
the dimension header, even when the rectangle has no rows. The gcd, exact
division and sign selection are treated separately from the final scale.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters CVPBase.Distance
open LinftySVP.Algorithm (Program)

/-- Width of one product of a saved integer and a decoded guest word. -/
def productBits (L H : ℕ) : ℕ := H + 17 + 32 * Nat.pow (L + H + 1) 4

/-- Width of a row sum, including every partial sum. -/
def imageBits (L H : ℕ) : ℕ := L + productBits L H

/-- Width after primitive reduction, sign selection and multiplication. -/
def outputBits (L H : ℕ) : ℕ := H + 1 + imageBits L H

variable {m n L H w : ℕ} {c : NetTape.Call m n} {z : Coeff n}
  {S : Program} {T : Cost}

theorem productBits_eq (L H : ℕ) : productBits L H = H + 17 + replyBits L H / 2 := by
  unfold productBits replyBits
  omega

private theorem sum_magnitude {α : Type*} (f : α → ℤ) (hf : ∀ j, (f j).natAbs.size ≤ w)
    (js : List α) :
    (js.foldr (fun j a => f j + a) 0).natAbs ≤ js.length * 2^w := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (Nat.size_le.mp (hf j)).le ih)

/-- The bound allows repeats and arbitrary order, subject only to a term count. -/
theorem foldr_size {α : Type*} (f : α → ℤ) (hf : ∀ j, (f j).natAbs.size ≤ w)
    (js : List α) (hj : js.length ≤ n) :
    (js.foldr (fun j a => f j + a) 0).natAbs.size ≤ n.size + w := by
  rw [Nat.size_le, pow_add]
  exact (sum_magnitude f hf js).trans_lt
    (Nat.mul_lt_mul_of_pos_right (hj.trans_lt (Nat.lt_size_self _)) (Nat.two_pow_pos _))

theorem foldl_size {α : Type*} (f : α → ℤ) (hf : ∀ j, (f j).natAbs.size ≤ w)
    (js : List α) (hj : js.length ≤ n) :
    (js.foldl (fun a j => a + f j) 0).natAbs.size ≤ n.size + w := by
  rw [List.foldl_eq_foldr_reverse]
  change (js.reverse.foldr (fun j a => a + f j) 0).natAbs.size ≤ _
  simp_rw [add_comm _ (f _)]
  exact foldr_size f hf js.reverse (by simpa)

theorem subset_sum_size (f : Fin n → ℤ) (hf : ∀ j, (f j).natAbs.size ≤ w)
    (js : Finset (Fin n)) : (∑ j ∈ js, f j).natAbs.size ≤ n.size + w := by
  rw [Nat.size_le, pow_add]
  calc
    _ ≤ ∑ j ∈ js, (f j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _j ∈ js, 2^w := Finset.sum_le_sum fun i _ => (Nat.size_le.mp (hf i)).le
    _ = js.card * 2^w := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_right
      ((show js.card ≤ n by simpa using Finset.card_le_univ js).trans_lt (Nat.lt_size_self _))
      (Nat.two_pow_pos _)

/-- Every accumulator in the actual gcd fold fits, including the empty fold. -/
theorem Words.gcd_fold (hz : Words z w) (js : List (Fin n)) :
    (js.foldr (fun j g => (Int.gcd (z j) g : ℤ)) 0).natAbs.size ≤ w := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    rw [List.foldr_cons, Int.natAbs_natCast, Int.gcd_def]
    by_cases h : (z j).natAbs = 0
    · rw [h, Nat.gcd_zero_left]
      exact ih
    · exact (Nat.size_le_size (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
        (Nat.gcd_dvd_left _ _))).trans (hz j)

theorem Words.gcd (hz : Words z w) : (Forced.computeGcd z).natAbs.size ≤ w :=
  hz.gcd_fold (List.finRange n)

/-- Exact division shrinks magnitudes. The statement also holds at gcd zero. -/
theorem quotient_le (z : Coeff n) (i : Fin n) :
    (z i / Forced.computeGcd z).natAbs ≤ (z i).natAbs := by
  have hd : Forced.computeGcd z ∣ z i := by
    rw [Forced.computeGcd_eq]
    exact Finset.gcd_dvd (Finset.mem_univ _)
  rw [Int.natAbs_ediv_of_dvd hd]
  exact Nat.div_le_self ..

/-- Orientation changes no magnitude. This proof follows both branches of
the scan as well as the explicit all-zero branch of the program. -/
theorem core_le (z : Coeff n) (i : Fin n) :
    (Forced.computeCore z i).natAbs ≤ (z i).natAbs := by
  unfold Forced.computeCore
  dsimp only
  split
  · exact Nat.zero_le _
  · cases Forced.firstIndex (fun j => (z j / Forced.computeGcd z).natAbs) with
    | none => exact quotient_le z i
    | some j =>
      simp only
      split
      · rw [Int.natAbs_neg]
        exact quotient_le z i
      · exact quotient_le z i

theorem Words.core (hz : Words z w) : Words (Forced.computeCore z) w :=
  fun i => (Nat.size_le_size (core_le z i)).trans (hz i)

/-- The arithmetic on an issued call and a concrete reply. All folds have
their real initial values. The list quantifiers include prefixes and suffixes. -/
structure DecodeBounds (c : NetTape.Call m n) (z : Coeff n) (L H : ℕ) : Prop where
  reply : Words z (replyBits L H / 2)
  product : ∀ i j, (c.change i j * z j).natAbs.size ≤ productBits L H
  partialSum : ∀ i (js : Finset (Fin n)), (∑ j ∈ js, c.change i j * z j).natAbs.size ≤
    imageBits L H
  right : ∀ i (js : List (Fin n)), js.length ≤ n →
    (js.foldr (fun j a => c.change i j * z j + a) 0).natAbs.size ≤ imageBits L H
  left : ∀ i (js : List (Fin n)), js.length ≤ n →
    (js.foldl (fun a j => a + c.change i j * z j) 0).natAbs.size ≤ imageBits L H
  image : Words (Forced.computeImage c.change z) (imageBits L H)
  gcd : (Forced.computeGcd (Forced.computeImage c.change z)).natAbs.size ≤ imageBits L H
  quotient : ∀ i, let v := Forced.computeImage c.change z
                  (v i / Forced.computeGcd v).natAbs.size ≤ imageBits L H
  oriented : Words (Forced.computeDecode c.change z) (imageBits L H)
  output : Words (c.decode z) (outputBits L H)
  wire : (answer (c.decode z)).length ≤ n * (2 * outputBits L H + 2) + 1

/-- Pure arithmetic interface, also usable directly on a parsed buffer. -/
theorem decode (hc : RequestBounds c L H) (hz : Words z (replyBits L H / 2)) :
    DecodeBounds c z L H := by
  have prod (i j : Fin n) : (c.change i j * z j).natAbs.size ≤ productBits L H := by
    rw [productBits_eq]
    exact (mul_size ..).trans (Nat.add_le_add (hc.change i j) (hz j))
  have sum : n.size + productBits L H ≤ imageBits L H := Nat.add_le_add_right hc.rankBits _
  have right (i : Fin n) (js : List (Fin n)) (hj : js.length ≤ n) :=
    (foldr_size _ (prod i) js hj).trans sum
  have image : Words (Forced.computeImage c.change z) (imageBits L H) :=
    fun i => right i (List.finRange n) (by simp)
  have oriented : Words (Forced.computeDecode c.change z) (imageBits L H) := image.core
  have output : Words (c.decode z) (outputBits L H) :=
    fun i => (mul_size c.multiplier (Forced.computeDecode c.change z i)).trans
      (Nat.add_le_add hc.multiplier (oriented i))
  exact ⟨hz, prod, fun i js => (subset_sum_size _ (prod i) js).trans sum, right,
    fun i js hj => (foldl_size _ (prod i) js hj).trans sum, image, image.gcd,
    fun i => (Nat.size_le_size (quotient_le _ i)).trans (image i), oriented, output, output.wire⟩

/-- Includes every wrong solver answer and the unpacked failure atom. -/
theorem service_decode (hc : RequestBounds c L H)
    (hz : z ∈ (NetCall.service S T c.query).support) : DecodeBounds c z L H :=
  decode hc (service_reply hc hz).2

theorem issued {A : Basis m n} {bits : NetTape.Tape n H}
    (req : NetTape.prepare A H bits = .ask c) (hz : z ∈ (NetCall.service S T c.query).support) :
    RequestBounds c (svpBits A).length H ∧ DecodeBounds c z (svpBits A).length H :=
  ⟨prepare req, service_decode (prepare req) hz⟩

end CVPRelease.NetBounds
