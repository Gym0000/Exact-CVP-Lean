import ExactCVP.ReleaseWeights
import ExactCVP.ReleaseLeafTV
import ExactCVP.ReleaseCoin
import ExactCVP.ReleaseSuffixCost
import ExactCVP.ReleaseSuffixLeaf

/-!
# Integer suffix sampling for finite Gaussian tables

* `build` computes and materializes the numerators once. Its arithmetic
  evaluations are identified in `buildTrace_spec` and bounded in `buildOps_input`.
* `draw` and `drawMany` only need the resulting array, a fallback, a decoder
  and the bit strings. `actual_mixture` gives the exact single-draw law.
* `tvDist_actual_le` compares the actual PMF to `target` for arbitrary scores,
  payloads, precision and attempt count. `categorical` includes bit budgets.
* `target_eq_table` identifies the Gaussian law for a deduplicated enumeration.
  `suffixRelease` supplies the integer, resource and LeafTV contracts together.

The draw is deterministic on a complete bit string. All distributional
statements below use the uniform law on those strings. The independent
repetition theorem keeps the prepared table fixed across the batch.
-/

noncomputable section

namespace CVPRelease.Suffix

open GDD.Prob

variable {N a : ℕ} {P Z Y : Type*}

/-- The same integer array is used on every tape. Mapping the executable
batch over independent tapes gives exactly the independent output law. -/
theorem drawMany_law (t : Table N) (fallback : Fin N) (f : Fin N → P) (r T : ℕ) :
    (iidList (fairTape t r) T).map (drawMany t fallback f) =
      iidList (actual t fallback f r) T := by
  induction T with
  | zero => rw [iidList_zero, iidList_zero, PMF.pure_map]; rfl
  | succ T ih =>
    rw [iidList_succ, iidList_succ, PMF.map_bind, actual, PMF.bind_map]
    refine congrArg (PMF.bind (fairTape t r)) ?_
    funext bits
    change ((iidList (fairTape t r) T).map (List.cons bits)).map (drawMany t fallback f) =
      (iidList (actual t fallback f r) T).map (List.cons (draw t fallback f bits))
    rw [← ih, PMF.map_comp, PMF.map_comp]
    rfl

/-- The TV budget for independent draws from one prepared table also
holds for repeated payloads and for the empty batch. -/
theorem tvDist_drawMany_le (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (hq : 0 < q)
    (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N) (f : Fin N → P) (T : ℕ) :
    let t := build v hN q (a + p + 3)
    tvDist ((iidList (fairTape t (p + 2)) T).map (drawMany t fallback f))
      (iidList (target v hN q f) T) ≤ T * (1 / 2 ^ p) := by
  dsimp only
  rw [drawMany_law]
  exact (tvDist_iidList_le _ _ T).trans (mul_le_mul_of_nonneg_left
    (tvDist_actual_budget v hN q hq ha p fallback f) (Nat.cast_nonneg _))

/-- The actual output is retained, including on exhaustion and at zero precision. -/
theorem actual_mem {S : Finset P} {f : Fin N → P} (he : Enumerates f S)
    (t : Table N) (fallback : Fin N) (r : ℕ) {y : P}
    (hy : y ∈ (actual t fallback f r).support) : y ∈ S := by
  rw [actual, PMF.support_map] at hy
  obtain ⟨bits, _, rfl⟩ := hy
  exact he.mem (drawIndex t fallback bits)

section Leaf

variable {W : LeafTV.Weights P} {R : LeafTV.ReverseLaw P Z} {S : Finset P}
  {f : Fin N → P} {v : Fin N → ℚ} {q : ℚ} {c : ℝ} {K : P → PMF Z} {τ η : ℝ}

/-- An end-to-end first-stage contract. The explicit fallback can be any
index, even one with zero stored mass. The only assumptions on the full
law beyond the retained rows concern the omitted mass and the reverse draw. -/
theorem suffixRelease (hN : 0 < N) (hq : 0 < q) (he : Enumerates f S) (hc : 0 < c)
    (hw : ∀ i, W.w (f i) = c * weight q (v i)) (ha : N ≤ 2 ^ a) (p : ℕ)
    (fallback : Fin N) (htail : W.omitted S ≤ τ)
    (hsecond : ∀ y ∈ S, tvDist (K y) (R.draw y) ≤ η) :
    let b := a + p + 3
    let t := build v hN q b
    (∀ i, lookup t i = (Coin.cutoffRun b ((v i - minimum v hN) / q)).out) ∧
      Resources t a p ∧
      LeafTV.TableGuarantee W R S (actual t fallback f (p + 2)) K τ (1 / 2 ^ p) η :=
  ⟨lookup_cutoff v hN q _ (by omega), build_resources v hN q ha p,
    tableGuarantee hN he hc hw hq ha p fallback htail hsecond⟩

/-- Direct use of the supplied guarantee, allowing an arbitrary deterministic
lift of the suffix and the conditional output. -/
theorem tvDist_leaf_batch_le (hN : 0 < N) (hq : 0 < q) (he : Enumerates f S) (hc : 0 < c)
    (hw : ∀ i, W.w (f i) = c * weight q (v i)) (ha : N ≤ 2 ^ a) (p : ℕ)
    (fallback : Fin N) (htail : W.omitted S ≤ τ)
    (hsecond : ∀ y ∈ S, tvDist (K y) (R.draw y) ≤ η) (lift : P × Z → Y) (T : ℕ) :
    let t := build v hN q (a + p + 3)
    tvDist (iidList (LeafTV.leaf (actual t fallback f (p + 2)) K lift) T)
      (iidList ((R.ideal W).map lift) T) ≤ T * (R.ε + τ + 1 / 2 ^ p + η) :=
  (tableGuarantee hN he hc hw hq ha p fallback htail hsecond).tvDist_iid_le lift T

end Leaf

end CVPRelease.Suffix
