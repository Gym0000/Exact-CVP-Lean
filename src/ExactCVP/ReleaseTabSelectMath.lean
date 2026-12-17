import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseDistinctRows
import ExactCVP.ReleaseDedupPayload
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseTrimRAM
import ExactCVP.ReleaseGramRebase

/-! Exact interpretation of the projected scores and the physical comparison. -/

namespace CVPRelease.TabSelect

open Spec (Basis Coeff)
open Split (IntTable)
open TableRows (distinct select score margin)
open CVPBase.Distance (squared)

structure Scalars where
  n₀ : ℕ
  e : ℤ
  b : ℤ
  q : ℤ

structure Buffers where
  rows : DistinctRows.Bases
  matrix : ℕ
  target : ℕ
  scores : ℕ
  ids : ℕ
  out : ℕ

/-- The numerator is multiplied in this order by the RAM. -/
def Scalars.cubic (c : Scalars) : ℤ :=
  (c.n₀ : ℤ) * c.n₀ * c.n₀ * c.b

/-- Axiom-free length observer for numerical budgets. The selector itself
computes the length by repeated Euclidean division. -/
def digits (u : ℕ) : ℕ := if u = 0 then 0 else u.log2 + 1

theorem digits_eq (u : ℕ) : digits u = u.size := by
  unfold digits
  split
  · next h => simp [h]
  · next h =>
    exact le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h)) (Nat.size_le.mpr Nat.lt_log2_self)

/-- The artificial ceiling depends only on the length of the raw count. -/
def params (B : Buffers) (c : Scalars) (u : ℕ) : TrimRAM.Params :=
  ⟨digits u, 0, c.e, c.cubic, c.q, B.scores, B.ids⟩

theorem params_a (B : Buffers) (c : Scalars) (u : ℕ) :
    (params B c u).a = u.size := digits_eq u

variable {p n u k : ℕ} {X : IntTable p n} {y : Fin p → ℤ}
  {c : Scalars} {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

/-- A positive common scale for the projected matrix and target. The
original squared scale is given by an independent signed fraction. -/
structure Represents (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (A : Basis p n) (t : Fin p → ℚ) (qSq : ℚ) : Prop where
  pos : 0 < c.e
  matrix : QueryRAM.Represents X c.e A
  target : ∀ i, (y i : ℚ) = (c.e : ℚ) * t i
  denom : 0 < c.q
  fraction : qSq = (c.b : ℚ) / c.q

theorem Represents.score_scaled (h : Represents c X y A t qSq) (z : Coeff n) :
    (ScoreRAM.score X y z : ℚ) = (c.e : ℚ)^2 * squared A t z := by
  rw [ScoreRAM.score, Int.cast_sum, squared, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ScoreRAM.square, Int.cast_pow, Int.cast_sub, h.target, ScoreRAM.dot,
    Int.cast_sum, ← mul_pow, mul_sub]
  simp only [Int.cast_mul, h.matrix i, mul_assoc, Finset.mul_sum]

theorem Represents.trim (h : Represents c X y A t qSq) (B : Buffers) (u : ℕ)
    (zs : List (Coeff n)) :
    TrimRAM.Represents (params B c u) A t (margin c.n₀ qSq) zs
      (ScoreRAM.scores X y zs.get) := by
  refine ⟨h.pos, h.denom, ?_, fun i => h.score_scaled (zs.get i)⟩
  simp only [params, Scalars.cubic, Int.cast_mul, Int.cast_natCast, TableRows.margin_eq,
    h.fraction]
  ring

theorem distinct_le (xs : List (Coeff n)) : (distinct xs).length ≤ xs.length := by
  rw [TableRows.distinct_eq]
  exact (List.dedup_sublist xs).length_le

/-- The minimum used by the chronological filter is exactly the observed
minimum, including when no point is observed. -/
theorem trim_distinct (A : Basis p n) (t : Fin p → ℚ) (δ : ℚ) (xs : List (Coeff n)) :
    CleanList.trim A t δ (distinct xs) = select (score A t) δ xs := by
  let zs := distinct xs
  by_cases hn : zs = []
  · simp only [select, show distinct xs = [] from hn]
    rfl
  obtain ⟨pick, j, hj, best⟩ := CleanList.choose_first A t hn
  have minEq : TableRows.minimum (score A t) zs =
      some (score A t (CleanList.choose A t zs)) := by
    refine (TableRows.minimum_eq_some ..).mpr
      ⟨⟨_, List.mem_of_getElem? hj, rfl⟩, fun z hz => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    rw [TableRows.score_eq, TableRows.score_eq]
    exact (best i z hi).1
  simp only [select, CleanList.trim, ← show zs = distinct xs from rfl, pick, minEq,
    Tiny.score_eq, TableRows.score_eq]

theorem exp_eq (B : Buffers) (c : Scalars) (u : ℕ) :
    (params B c u).exp = u.size := by simp [params, TrimRAM.Params.exp, digits_eq]

/-- Strict slack even at a power of two, and also on the empty input. -/
theorem never_overflows (B : Buffers) (c : Scalars) (hk : k ≤ u) (f : Fin k → ℤ) :
    (TrimRAM.survivors (params B c u) f).length < 2^(params B c u).exp := by
  rw [exp_eq]
  exact ((TrimRAM.seen_le _ f k).trans hk).trans_lt (Nat.lt_size_self _)

theorem selected_eq (B : Buffers) (c : Scalars) (hk : k ≤ u) (f : Fin k → ℤ) :
    TrimRAM.selected (params B c u) f = TrimRAM.survivors (params B c u) f :=
  ite_eq_left (never_overflows B c hk f).le

theorem Represents.selected (h : Represents c X y A t qSq) (B : Buffers)
    (xs : List (Coeff n)) :
    (TrimRAM.selected (params B c xs.length)
      (ScoreRAM.scores X y (distinct xs).get)).map (distinct xs).get =
        select (score A t) (margin c.n₀ qSq) xs := by
  rw [selected_eq B c (distinct_le xs), (h.trim B xs.length (distinct xs)).trim_eq,
    trim_distinct]

/-- Project after any integral rebasing, carrying the existing denominator. -/
theorem of_cut {D : ℤ} {M : GramCore.Data p n} {v : GramCore.Column p}
    (h : GramRebase.Represents M v D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ n) (n₀ : ℕ) (b q : ℤ) (hq : 0 < q) :
    Represents ⟨n₀, GramRebase.scale M v D k, b, q⟩ (GramRebase.projected M v k)
      (GramCore.run M v k).target (Projector.image A k) (RationalChart.projectOff A k t)
      ((b : ℚ) / q) := by
  obtain ⟨pos, mat, tgt⟩ := h.at_cut full hk
  exact ⟨pos, mat, fun i => (GramInteger.cast_apply _ i).trans (congrFun tgt i), hq, rfl⟩

#print axioms Scalars.cubic
#print axioms Represents.score_scaled
#print axioms Represents.selected
#print axioms of_cut

end CVPRelease.TabSelect
