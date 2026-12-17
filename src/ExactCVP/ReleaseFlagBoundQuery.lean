import ExactCVP.ReleaseFlagBoundBits

/-!
# Projection and reply sizes

At every stage a single application of the projection bound covers
every cut. A second determinant estimate is unnecessary even for the
Gram–Schmidt data of the projected query. A comparison at the current
cut suffices to control any proposed pivot tuple.
-/

namespace CVPRelease.FlagBound

open Spec Spine CVPBase CVPBase.Distance RationalChart
open FlagStep (Changes run queryAt)
open Projector (squares)
open LinftySVP.Algorithm (bits Memory)
open SVPBoost (greedy Tie Tape)

variable {m n B : ℕ} {A : Basis m n} {cs : Changes n}

/-- Reduced rational fields of the query and of the Gram–Schmidt table. -/
def projectionBits (m n B : ℕ) : ℕ := ProjectionBits.poly m n (basisBits m n B)

/-- Maximum encoded length of a projected SVP instance. -/
def queryBits (m n B : ℕ) : ℕ := wireBits m n (projectionBits m n B)

/-- Magnitude bits for an arbitrary tuple meeting the first-column comparison. -/
def coeffBits (m n B : ℕ) : ℕ := halfWire m n (projectionBits m n B) + (m + B)

/-- The zero target is available even when the input fields are vacuous. -/
theorem zero_fits (m n B : ℕ) : Fits (basisBits m n B) 0 := by
  have h : 1 < (2 : ℕ) ^ basisBits m n B := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  exact ⟨Nat.zero_lt_one.trans h, h⟩

/-- Uniformity also holds for any extra target within the stage budget. -/
theorem Accepted.projections (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (k : ℕ) {t : Fin m → ℚ}
    (ht : ∀ r, Fits (basisBits m n B) (t r)) :
    ProjectionBits.Bounds (projectionBits m n B) (run A cs k).basis t := by
  obtain ⟨cuts, gs, len⟩ := ProjectionBits.uniform (h.represents hA k).independent
    (h.basis_fits ha k) ht
  exact ⟨fun l hl => (cuts l hl).1, fun l hl => (cuts l hl).2.1,
    fun l hl => (cuts l hl).2.2, gs, len⟩

theorem Accepted.gs_fits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (k : ℕ) (j : Fin n) :
    (∀ r, Fits (projectionBits m n B) (Exact.gs (run A cs k).basis j r)) ∧
    Fits (projectionBits m n B) (squares (run A cs k).basis j) := by
  have hb := h.projections hA ha k (t := 0) (fun _ => zero_fits m n B)
  rw [Exact.gs_eq, Projector.squares_eq]
  exact ⟨hb.gs j, hb.lengthSq j⟩

/-- The same budget works on every further cut inside the actual query. -/
theorem Accepted.query_projections (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) :
    ProjectionBits.Bounds (projectionBits m n B) (queryAt A cs i) 0 := by
  have hb := (h.projections hA ha i.val (t := 0) (fun _ => zero_fits m n B)).suffix i.isLt.le
  rw [projectOff_eq, map_zero] at hb
  exact hb

theorem Accepted.query_fits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) (r : Fin m) (j : Fin (n - i.val)) :
    Fits (projectionBits m n B) (queryAt A cs i r j) :=
  (h.query_projections hA ha i).inputs.1 r j

theorem Accepted.query_length (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) :
    (svpBits (queryAt A cs i)).length ≤ queryBits m n B :=
  wire_le (Nat.sub_le n i.val) (h.query_fits hA ha i)

/-- No provenance assumption on the proposed tuple is necessary. -/
theorem Accepted.compared_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) {z : Coeff (n - i.val)}
    (hz : squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i) :
    ∀ j, bits (z j) ≤ coeffBits m n B := by
  have hm : (m : ℚ) ≤ ((2 : ℚ) ^ m) ^ 2 := by
    have hpow : (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact hpow.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  have hs : squared (queryAt A cs i) 0 z ≤ ((2 : ℚ) ^ (m + B)) ^ 2 := by
    rw [pow_add, mul_pow]
    exact (hz.trans (h.gs_bound ha _ i)).trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  intro j
  exact (ShortBits.point_size_le _ (h.legal hA i).2 (point_norm_le hs) j).trans
    (Nat.add_le_add_right (halfWire_le (Nat.sub_le n i.val) (h.query_fits hA ha i)) _)

/-- The witness for each transcript entry can be supplied together
with a budget for the whole tagged tuple, including a nonprimitive reply. -/
theorem Accepted.pivot_witness (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) :
    ∃ z : Coeff (n - i.val), cs i = Pivot.pivot z ∧ z ≠ 0 ∧
      squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i ∧
      (∀ j, bits (z j) ≤ coeffBits m n B) ∧
      (answer z).length ≤ n * (2 * coeffBits m n B + 2) + 1 := by
  obtain ⟨z, eq, nz, hz⟩ := h i
  have hw := h.compared_bits hA ha i hz
  exact ⟨z, eq, nz, hz, hw, (ShortBits.answer_length_of_size (z := z) hw).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le n i.val)) _)⟩

/-- Full signed fields of the greedy winner fit the query wire. This
includes the fallback and any tape that failed to contain a shortest answer. -/
theorem Accepted.greedy_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) (tie : Tie (n - i.val)) (xs : Tape (n - i.val)) :
    let z := greedy (run A cs i.val).basis i tie xs
    z ≠ 0 ∧ squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i ∧
      (∀ j, 2 * bits (z j) + 2 ≤ queryBits m n B) ∧
      (answer z).length ≤ (n - i.val) * queryBits m n B + 1 := by
  obtain ⟨safe, hle⟩ := SVPBoost.greedy_safe _ i (h.represents hA i.val).independent tie xs
  have hl := h.query_length hA ha i
  exact ⟨safe.ne, hle, fun j => (safe.fields j).trans hl,
    safe.rankLength.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)⟩

/-- On arbitrary raw memory, rejection leaves the incumbent unchanged.
Every decoded tuple, including a losing or zero tuple, has a polynomial
total width. This does not place any bound on unparsed memory. -/
theorem Accepted.raw_reply (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) (g : Memory) :
    let Q := queryAt A cs i
    let cap := ShortBits.cap (svpBits Q).length
    let reply := Decode.reply (n - i.val) cap g
    (¬ Decode.Accepts (n - i.val) cap g → reply = none ∧
      ∀ tie z, SVPBoost.update Q tie z reply = z) ∧
    (∀ z, reply = some z → (answer z).length ≤ queryBits m n B ^ 2 ∧
      ∀ j, 2 * bits (z j) + 3 ≤ queryBits m n B ^ 2) := by
  intro Q cap reply
  have hp := (h.legal hA i).1
  constructor
  · intro bad
    exact ⟨(Decode.reply_none_iff hp).mpr bad, fun tie => SVPBoost.raw_rejected Q hp tie bad⟩
  · intro z hz
    have hc : cap ≤ queryBits m n B ^ 2 :=
      (ShortBits.cap_mono (h.query_length hA ha i)).trans_eq (ShortBits.cap_eq _)
    exact ⟨(Decode.reply_length hp hz).trans hc,
      SVPBoost.coordinate_width ((Decode.reply_widths hp hz).trans hc)⟩

#print axioms projectionBits
#print axioms queryBits
#print axioms coeffBits

end CVPRelease.FlagBound
