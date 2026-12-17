import ExactCVP.ReleaseRecursiveWidthInduction

/-!
# Uniform hard bounds for the public construction

The returned list can be empty or incorrect. The only probabilistic
premise is membership in the support of the unconditioned constructor.
-/

namespace CVPRelease.RecursiveWidth

open CVP.IntegerAveraging RecPlan CVPBase.Encoding

variable {p m n b W r U : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}
    {ys : List (Vec (m-(Projector.step A v n).cut.val))}

/-- The canonical signed coefficient fields, in order, at fixed shape. -/
theorem payload_length {xs : List (Vec r)} (h : ∀ y ∈ xs, ForestBound.Fits U y) :
    (encode (xs.flatMap List.ofFn)).length ≤ xs.length * (r * (2*U+2)) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y xs ih =>
    have hy := h y List.mem_cons_self
    have row : (encode (List.ofFn y)).length ≤ r * (2*U+2) := by
      rw [Wire.encode_length, List.map_ofFn, List.sum_ofFn]
      calc
        _ ≤ ∑ _ : Fin r, (2*U+2) :=
          Finset.sum_le_sum fun i _ =>
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hy.size i)) 2
        _ = _ := by simp
    rw [List.flatMap_cons, Wire.encode_length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm (_ * _)]
    exact Nat.add_le_add row (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem TableBounds.payload {xs : List (Vec r)} (h : TableBounds n b U xs) :
    (encode (xs.flatMap List.ofFn)).length ≤ rowCap n b r * (r * (2*U+2)) :=
  (payload_length h.fits).trans (Nat.mul_le_mul_right _ h.length)

/-- The rank-sensitive form keeps the number of columns after the first cut. -/
theorem build_rank_bounds (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (hys : ys ∈ (build fair n b A t v).support) :
    TableBounds n b ((m-(Projector.step A v n).cut.val) * increment p n W) ys :=
  grow_bounds ok hm hA red hv ha ht hV (f := m+1) hys

/-- The same arithmetic width at all supported outcomes and confidence levels. -/
theorem build_bounds (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (hys : ys ∈ (build fair n b A t v).support) :
    TableBounds n b (width p n W) ys :=
  (build_rank_bounds ok hm hA red hv ha ht hV hys).mono
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hm))

/-- Pointwise bit lengths of the actual signed magnitudes. -/
theorem build_width (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (hys : ys ∈ (build fair n b A t v).support) :
    ∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ width p n W :=
  fun y hy => ((build_bounds ok hm hA red hv ha ht hV hys).fits y hy).size

/-- The rank-only width can also be replaced by the degree-eleven
polynomial, including in the strict power-of-two inequality. -/
theorem build_polynomial (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (hys : ys ∈ (build fair n b A t v).support) :
    ∀ y ∈ ys, ∀ j, (y j).natAbs < 2 ^ polynomial p n W :=
  ((build_bounds ok hm hA red hv ha ht hV hys).mono (width_le_polynomial ..)).fits

/-- All three initial widths can be obtained by a single maximum. -/
def inputWidth (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) : ℕ :=
  max (LevelBits.inputWidth A t) (ScalarBounds.ratBits v)

theorem inputWidth_le_iff : inputWidth A t v ≤ W ↔
    (∀ i j, Spine.Fits W (A i j)) ∧ (∀ i, Spine.Fits W (t i)) ∧ Spine.Fits W v := by
  rw [inputWidth, max_le_iff, LevelBits.inputWidth_le_iff, CenterBits.fits_iff, and_assoc]

/-- Direct input-only version, with no external choice of width. -/
theorem from_input (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A) (hv : 0 < v)
    (hys : ys ∈ (build fair n b A t v).support) :
    TableBounds n b (width p n (inputWidth A t v)) ys := by
  obtain ⟨ha, ht, hV⟩ := (inputWidth_le_iff (A := A) (t := t) (v := v)).mp le_rfl
  exact build_bounds ok hm hA red hv ha ht hV hys

/-- The length bound does not need any geometric hypotheses. -/
theorem build_length (hys : ys ∈ (build fair n b A t v).support) :
    ys.length ≤ rowCap n b (m-(Projector.step A v n).cut.val) := by
  obtain ⟨ts, path⟩ := build_support_iff.mp hys
  cases path with
  | terminal => exact rowCap_pos ..
  | more _ _ x => exact TableRows.rows_length _ _ _ _ _ _ _ _ _ x

/-- Every supported table has at least one producing path. Every such path
satisfies the cumulative tape bound, including all repetitions. -/
theorem build_tapes (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (red : Projector.Reduced A)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v)
    (hys : ys ∈ (build fair n b A t v).support) :
    (∃ ts, Path n b (m+1) A t v ys ts) ∧
      ∀ ts, Path n b (m+1) A t v ys ts →
        PathBounds p n W b ys ts ∧ bitCount ts ≤ 2 * forestBits p n W b n := by
  refine ⟨build_support_iff.mp hys, fun ts path => ?_⟩
  have bound := all_paths ok hm hA red hv ha ht hV path
  exact ⟨bound, bound.total.trans (Nat.mul_le_mul_left _
    (forestBits_mono ((Nat.sub_le ..).trans hm)))⟩

/-- A single polynomial for a mark and its routing digits. This counts
every attempt of both samplers, even when a draw accepts immediately. -/
theorem record_bits_le (p n W b : ℕ) :
    markBits p n W (8*n+b+5) + Regime.pad n ≤
      10^12 * (p+n+W+b+1)^16 := by
  let d := p+n+W+b
  have hn : n ≤ d := by omega
  have hb : b ≤ d := by omega
  have hw := (pad_le n).trans hn
  have hf : fieldCap p n W ≤ 32*(d+1)^9 := by
    refine (fieldCap_le ..).trans ?_
    gcongr
    omega
  simp only [markBits, ScalarBounds.tapeBound, ScalarBounds.attempts, Nat.pow_eq]
  calc
    _ ≤ (d^3+2)*(2*(8*d+d+5)+d^3+3) +
        d * (774840978*(d^3+3)^2 * (32*(d+1)^9 + 4*d^3 + 42)) + d := by gcongr
    _ ≤ 10^12 * (d+1)^16 := by ring_nf; omega

/-- The exponential factor uses only the dimension after the current
cut and the original padding. The remaining factor is polynomial. -/
theorem PathBounds.total_le {xs : List (Vec r)} {ts : List Tape}
    (h : PathBounds p n W b xs ts) :
    bitCount ts ≤ 2^(r+5*CVP.Parameters.padding n+5) *
      (r+CVP.Parameters.padding n+b+1) * (10^12 * (p+n+W+b+1)^16) := by
  refine h.total.trans ?_
  rw [forestBits, rowCap_eq, ← Regime.pad_eq, ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_comm 2 (2 ^ _), ← pow_succ]
  exact Nat.mul_le_mul_left _ (record_bits_le ..)

end CVPRelease.RecursiveWidth
