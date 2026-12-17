import ExactCVP.ReleaseMovesLaw
import ExactCVP.ReleaseMovesTest

/-!
# The bounded list of moves

Clipping changes a coefficient only when it cannot hit any required center.
A replacement by zero does not introduce new coverage, since the correction
procedure already has a zero move at the head of its table.
-/

namespace CVPRelease.Moves

open CVP CVP.FixedMoves CVP.ListCard CVP.NetMass CVP.GaussianMass
open GDD.Prob

variable {m n d u : ℕ} (A : Spec.Basis m n) {q : ℚ}

/-- Keep all positions and all repetitions, with zero in rejected positions. -/
def keep (u : ℕ) (xs : List (Spec.Coeff n)) : List (Spec.Coeff n) := xs.map (clip A u)

theorem keep_length (u : ℕ) (xs : List (Spec.Coeff n)) :
    (keep A u xs).length = xs.length := List.length_map ..

theorem keep_bound (u : ℕ) (xs : List (Spec.Coeff n)) :
    ∀ c ∈ keep A u xs, ‖point A c‖ ≤ (2:ℝ)^u := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  exact clip_bound A u a

/-- Every hit survives unchanged, including repeated copies of the same hit. -/
theorem clip_hit (hq : 0 < q) (hn : 132*d ≤ n)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^u)
    {v : Ambient m} (small : Q (Real.sqrt (q:ℝ)) v ≤ 8*d)
    {c : Spec.Coeff n} (hit : c ∈ Weak.close A v) : clip A u c = c :=
  clip_of_le A (hit_bound (Real.sqrt_pos.mpr (by exact_mod_cast hq)) hn room small hit)

/-- Every clipped list entry comes from the original table or its zero head. -/
theorem keep_subset (u : ℕ) (xs : List (Spec.Coeff n)) :
    0 :: keep A u xs ⊆ 0 :: xs := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact List.mem_cons_self
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  rcases le_or_gt ‖point A a‖ ((2:ℝ)^u) with h | h
  · rw [clip_of_le A h]
    exact List.mem_cons_of_mem _ ha
  · rw [clip_of_gt A h]
    exact List.mem_cons_self

/-- Equality of the two coverage events holds pointwise on all lists. -/
theorem covered_keep_iff (hq : 0 < q) (hn : 132*d ≤ n)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^u) (xs : List (Spec.Coeff n)) :
    NetDepth.Covered A d q (keep A u xs) ↔ NetDepth.Covered A d q xs := by
  constructor
  · intro net v hv small
    obtain ⟨c, hc, hit⟩ := net v hv small
    exact ⟨c, keep_subset A u xs hc, hit⟩
  · intro net v hv small
    obtain ⟨c, hc, hit⟩ := net v hv small
    refine ⟨c, ?_, hit⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, clip_hit A hq hn room small hit⟩)

variable {S : FasterSVP.RAM.Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)

/-- Distribution on the actual bounded coefficient list. Only the repetition
count uses the rank budget. No target or width is an argument. -/
noncomputable def sample (u d k : ℕ) : PMF (List (Fin n → ℤ)) :=
  (stream A hS u (repetitions (height A u) d k)).map (keep A u)

theorem sample_eq (u d k : ℕ) :
    let H := Weak.height A u
    sample A hS u d k =
      (iidList (Weak.draw A S (Rect.cost hS) H)
        (Weak.tax H * 2^(132*d+1) * (H+k+2))).map (keep A u) := by
  rw [sample, height_eq, repetitions_eq]
  rfl

/-- Length and radius hold on the entire support, even on coverage failure. -/
theorem sample_support {k : ℕ} {xs : List (Spec.Coeff n)}
    (hx : xs ∈ (sample A hS u d k).support) :
    xs.length = repetitions (Weak.height A u) d k ∧
      ∀ c ∈ xs, ‖point A c‖ ≤ (2:ℝ)^u := by
  rw [sample, height_eq, PMF.mem_support_map_iff] at hx
  obtain ⟨ys, hy, rfl⟩ := hx
  exact ⟨(keep_length A u ys).trans (stream_length A hS hy), keep_bound A u ys⟩

variable (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hg : logRatio (groupOf A) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^u)

include hA hq hd hn hg room in
theorem sample_failure (k : ℕ) :
    eventProb (sample A hS u d k) {xs | NetDepth.Covered A d q xs}ᶜ ≤
      1 / (2:ℝ)^(k+2) := by
  rw [sample, height_eq, eventProb_map]
  have eq : keep A u ⁻¹' {xs | NetDepth.Covered A d q xs}ᶜ =
      {xs | NetDepth.Covered A d q xs}ᶜ := by
    ext xs
    exact not_congr (covered_keep_iff A hq hn room xs)
  rw [eq]
  exact stream_failure A hS hA hq hd hn hg room k

include hA hq hd hn hg room in
theorem sample_covered (k : ℕ) :
    1 - 1 / (2:ℝ)^k ≤ eventProb (sample A hS u d k) {xs | NetDepth.Covered A d q xs} := by
  have h := sample_failure A hS hA hq hd hn hg room k
  rw [eventProb_compl] at h
  exact sub_le_comm.mp (h.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))))

end CVPRelease.Moves
