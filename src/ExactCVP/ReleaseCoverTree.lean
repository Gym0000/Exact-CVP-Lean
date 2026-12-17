import ExactCVP.ReleaseCoverProb
import ExactCVP.ReleaseCoverBounds

/-!
# Coverage by actual auxiliary trees

The depth parameter is `j` (there are `j + 1` route digits). The accuracy
parameter `k` affects only the number of repetitions. Width, position and the
ideal Gaussian appear in the analysis, never as an oracle for the tree.
-/

noncomputable section
namespace CVPRelease.Cover

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream CVP.RankGap CVP.ParityMass
open GDD.Prob

variable {m n n₀ N j w B : ℕ} {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec n) (order : Fin n ≃ Fin (15 * 0) ⊕ Fin m)
    {s' q Q : ℝ} (t : E)

/-- Finite-bit marks with the actual routing law and fixed input length. -/
def batchLaw (N : ℕ) [NeZero N] (j w : ℕ) (sample : (Fin B → Bool) → Vec n) :
    PMF (Batch N n) :=
  Poisson.iid (Poisson.routed N ((Poisson.uniform (Fin B → Bool)).map sample) j)
    (2 ^ (n + 4 * w))

/-- Both caps in the projection instance have exponent `n + 4*w`. -/
def output (w : ℕ) (xs : Batch N n) : List (Vec n) :=
  capped (CircleTree.rules (d := 0) e M b order) (2 ^ (n + 4 * w)) (2 ^ (n + 4 * w)) xs

/-- One execution returns every decoded point in emission order. -/
def one (w : ℕ) (xs : Batch N n) : List K :=
  points (output e M b order w) b.symm xs

/-- The law of a list from one execution, with multiplicities intact. -/
def oneLaw (N : ℕ) [NeZero N] (j w : ℕ) (sample : (Fin B → Bool) → Vec n) :
    PMF (List K) :=
  (batchLaw N j w sample).map (one e M b order w)

/-- Independently draw whole output lists, then concatenate them. -/
def repeated (N : ℕ) [NeZero N] (j w : ℕ) (sample : (Fin B → Bool) → Vec n) (R : ℕ) :
    PMF (List K) :=
  (iidList (oneLaw e M b order N j w sample) R).map List.flatten

theorem one_length_le (w : ℕ) (xs : Batch N n) :
    (one e M b order w xs).length ≤ 2 ^ (n + 4 * w) := by
  rw [one, points, List.length_map, output, capped_exact, List.length_take]
  exact min_le_left _ _

@[simp] theorem one_nil (w : ℕ) :
    one e M b order w ([] : Batch N n) = [] := by
  simp [one, points, output, capped_exact, outputs, PairStream.run]

/-- A deterministic length bound, even for arbitrary ragged input batches. -/
theorem collect_length_le (w : ℕ) (history : List (Batch N n)) :
    (collect (one e M b order w) history).length ≤ history.length * 2 ^ (n + 4 * w) := by
  induction history with
  | nil => simp [collect]
  | cons xs h ih =>
    rw [collect, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih (one_length_le e M b order w xs)

variable [NeZero N] (sample : (Fin B → Bool) → Vec n)

/-- Raw histories have exactly the specified number of batches, records and
route digits. No restriction on the number of matches is imposed. -/
theorem history_shape (j w R : ℕ) {history : List (Batch N n)}
    (h : history ∈ (iidList (batchLaw N j w sample) R).support) :
    history.length = R ∧ ∀ xs ∈ history, xs.length = 2 ^ (n + 4 * w) ∧
      ∀ r ∈ xs, r.inner.length = j := by
  rw [← Routed.same_iid] at h
  refine ⟨Poisson.iid_length _ _ _ h, Poisson.iid_forall _ _ ?_ _ _ h⟩
  intro xs hx
  unfold batchLaw at hx
  exact ⟨Poisson.iid_length _ _ _ hx,
    Poisson.iid_forall _ _ (Poisson.routed_depth _ j) _ _ hx⟩

/-- Equivalently sample raw records and apply the deterministic function
directly to the history. This identity holds without any accuracy assumption. -/
theorem repeated_eq_raw (j w R : ℕ) :
    repeated e M b order N j w sample R =
      (iidList (batchLaw N j w sample) R).map (collect (one e M b order w)) :=
  (iid_collect _ _ _).symm

/-- At `d = 0` the coefficient set is a singleton. Thus a hit is
exactly membership of the specified point in the decoded list. -/
theorem hit_eq (v : K) (hs : 0 < s') (j w : ℕ) :
    TreeHit.hit (d := 0) (N := N) e M b order v s' j n w sample =
      eventProb (oneLaw e M b order N j w sample) {ys | v ∈ ys} := by
  rw [oneLaw, eventProb_map, TreeHit.hit]
  unfold batchLaw
  congr 1
  ext xs
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, one, points, output, List.mem_map,
    Reference.good, Neighborhood.coefficients_zero K hs, Set.mem_singleton_iff,
    Nat.sub_zero, Nat.mul_zero, Nat.add_zero]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K]
    (hj : 3 ≤ j) (hN : N = 4 ^ (j + 1)) (hw : (2 * (j + 1) + 1) * (j + 1) + 4 ≤ w)
    (hq : 0 < q) (hn₀ : 4 ≤ n₀) (hQ : 2 * (n₀ : ℝ) ≤ Q) (hscale : Q ^ 2 * q ≤ s')
    (light : 2 * N * mass (K : Set E) s' ≤ (2 : ℝ) ^ w)
    (prec : ((2 ^ (n + 4 * w) : ℕ) : ℝ) *
      tvDist (TreeHit.leaf (d := 0) e M b t (width_pos hq hn₀ hQ hscale) (j + 1))
        ((Poisson.uniform (Fin B → Bool)).map sample) ≤ 1 / (2 : ℝ) ^ w / 16)

include hj hN hw hq hn₀ hQ hscale light prec

/-- Every point in the cubic suffix table has the same one-tree lower bound.
The only comparison with an ideal law is the stated leaf TV estimate. -/
theorem point_hit {v : K} (hv : v ∈ Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) :
    1 / (16 * (2 : ℝ) ^ w) ≤
      eventProb (oneLaw e M b order N j w sample) {ys | v ∈ ys} := by
  have hs := width_pos hq hn₀ hQ hscale
  rw [← hit_eq e M b order sample v hs, mul_comm, ← div_div]
  exact TreeHit.projection b t v e M order hj hN hw hs light
    (excess_le_one K t hq hn₀ hQ hscale hv) sample prec

/-- The event is a failure of simultaneous coverage of the entire finite
table. All repetitions are independent executions of the actual tree. -/
theorem coverage (R : ℕ) :
    eventProb (repeated e M b order N j w sample R)
        {ys | ¬ Covers (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) ys} ≤
      (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)).card *
        Real.exp (-(R : ℝ) / (16 * 2 ^ w)) := by
  rw [repeated_eq_raw, eventProb_map]
  have hp (v : K) (hv : v ∈ Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) :=
    point_hit e M b order t sample hj hN hw hq hn₀ hQ hscale light prec hv
  simp only [oneLaw, eventProb_map, Set.preimage_ofPred_eq] at hp
  have h := miss_set_le (batchLaw N j w sample) (one e M b order w) _ R hp
  rw [mul_neg, ← mul_div_assoc, mul_one, ← neg_div] at h
  exact h

/-- Explicit dyadic failure probability with an integer repetition budget. -/
theorem coverage_dyadic (k : ℕ) :
    eventProb (repeated e M b order N j w sample (repetitions n w k))
        {ys | ¬ Covers (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) ys} ≤
      1 / (2 : ℝ) ^ k :=
  (coverage e M b order t sample hj hN hw hq hn₀ hQ hscale light prec _).trans
    (dyadic (card_le K b t hq hn₀ hQ hscale light) k)

end CVPRelease.Cover
