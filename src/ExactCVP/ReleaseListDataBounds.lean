import ExactCVP.ReleaseListDataFamily

/-! # Arithmetic certificate for an original-rank list descriptor -/

namespace CVPRelease.ListData

open CVP.Parameters (Schedule cold hot labels table)
open Spec (Basis Coeff cvpBits)
open RootReturn (Data)
open TrialTable (coldPairs hotPairs)
open InputBounds (W)
open GridSolve (decode positions allowed)
open SpineBudget (Original backwards coefficients)
open RecPlan (fair)

variable {m n L : ℕ} {B : Basis m n} {t : Fin m → ℚ} {us : List (Coeff n)}
    {D : Data m n} {c : Schedule}

/-- The ordered pair of width words must occur in the appropriate array.
The hot margin uses a separate cold occurrence. Both pairs retain their raw words. -/
def WidthCases (c : Schedule) (D : Data m n) : Prop :=
  (D.d = cold c n ∧ D.a = n - labels c n ∧ (D.x, D.y) ∈ coldPairs D.A c ∧
    D.b = 0 ∧ D.q = 1) ∨
  (D.d = hot c n ∧ D.a = table n ∧ (D.x, D.y) ∈ hotPairs D.A c ∧
    ∃ u ∈ coldPairs D.A c, D.b = ((labels c n * u.1 : ℕ) : ℤ) ∧ D.q = (u.2 : ℤ))

theorem WidthCases.pair (h : WidthCases c D) : (D.x, D.y) ∈ GridSwitch.listAt D.A D.d := by
  rcases h with ⟨d, _, mem, _⟩ | ⟨d, _, mem, _⟩ <;> rw [d] <;> exact mem

theorem WidthCases.depths (h : WidthCases c D) (main : Regime.main c n = true) :
    0 < D.d ∧ D.d ≤ n ∧ 0 < D.a ∧ D.a ≤ n := by
  have valid := Regime.runs_iff.mp main
  have rank := valid.rank
  have low := valid.reduction
  obtain ⟨cl, lh, hn⟩ := GridArgs.nested c n
  have lt : labels c n < n := by unfold labels; omega
  rcases h with ⟨d, a, _⟩ | ⟨d, a, _⟩
  · omega
  · rw [a, table]
    omega

theorem WidthCases.margin (h : WidthCases c D) (f : Family c D.A t us L) :
    0 ≤ D.b ∧ 0 < D.q ∧ D.b.natAbs.size ≤ W L ∧ D.q.natAbs.size ≤ W L := by
  rcases h with ⟨_, _, _, b, q⟩ | ⟨_, _, _, u, hu, b, q⟩
  · rw [b, q]
    exact ⟨le_rfl, one_pos, Nat.zero_le _, InputBounds.W_pos L⟩
  · have p := f.pair (d := cold c n) hu
    rw [b, q, Int.natAbs_natCast, Int.natAbs_natCast]
    exact ⟨Int.natCast_nonneg _, Int.natCast_pos.mpr p.positive.2, p.product c, p.denom⟩

/-- Both rational values are fixed by the original words. This statement
does not choose a new pair by inverting membership of a decoded list. -/
theorem WidthCases.ratios (h : WidthCases c D) :
    (D.x : ℚ) / D.y = decode (D.x, D.y) ∧
    ((D.d = cold c n ∧ D.a = n - labels c n ∧ (D.x, D.y) ∈ coldPairs D.A c ∧
        (D.b : ℚ) / D.q = 0) ∨
      (D.d = hot c n ∧ D.a = table n ∧ (D.x, D.y) ∈ hotPairs D.A c ∧
        ∃ u ∈ coldPairs D.A c, D.b = ((labels c n * u.1 : ℕ) : ℤ) ∧ D.q = (u.2 : ℤ) ∧
          (D.b : ℚ) / D.q = ActualTags.tolerance c n (decode u))) := by
  refine ⟨(GridSolve.decode_eq (D.x, D.y)).symm, ?_⟩
  rcases h with ⟨d, a, mem, b, _⟩ | ⟨d, a, mem, u, hu, b, q⟩
  · exact Or.inl ⟨d, a, mem, by rw [b, Int.cast_zero, zero_div]⟩
  · exact Or.inr ⟨d, a, mem, u, hu, b, q, by rw [b, q, FuelRate.margin_eq]⟩

/-- Arithmetic shared by both kinds of request. No address, stored
image, service guarantee or favorable geometric event occurs in the
certificate. The last field is universal over the unprocessed marginal. -/
structure Bounds (c : Schedule) (D : Data m n) (L : ℕ) : Prop
    extends MoveBounds D.A D.d L D.us where
  main : Regime.main c n = true
  rows : m ≤ L
  cols : n ≤ L
  entries : m*n + m ≤ L
  rank : 0 < n
  dimension : n ≤ m
  full : LinearIndependent ℚ D.A.col
  widths : WidthCases c D
  depth : 0 < D.d ∧ D.d ≤ n
  allowance : 0 < D.a ∧ D.a ≤ n
  split : 15*D.d ≤ n
  valid : 0 < D.x ∧ 0 < D.y
  bNonneg : 0 ≤ D.b
  qPos : 0 < D.q
  xSize : D.x.size ≤ W L
  ySize : D.y.size ≤ W L
  bSize : D.b.natAbs.size ≤ W L
  qSize : D.q.natAbs.size ≤ W L
  positive : 0 < (D.x : ℚ) / D.y
  fits : Spine.Fits (W L) ((D.x : ℚ) / D.y)
  marginNonneg : 0 ≤ (D.b : ℚ) / D.q
  marginFits : Spine.Fits (W L) ((D.b : ℚ) / D.q)
  wire : (cvpBits D.A D.t).length ≤ W L
  position : (D.x : ℚ) / D.y ∈ positions D.A D.d
  admissible : allowed D.A D.d ((D.x : ℚ) / D.y) = true
  original : Original D.A D.t ((D.x : ℚ) / D.y) ((D.b : ℚ) / D.q) D.d D.a L
    (backwards D.A ((D.x : ℚ) / D.y))
  raw : ∀ raw ∈ (GeneralForest.run fair D.d D.A D.t ((D.x : ℚ) / D.y) D.a
      (ForestInput.count n 4) 6).support,
    raw.length ≤ ForestInput.count n 4 * Front.cap D.a D.d (Regime.pad n) ∧
    FinishRate.rowWidth raw ≤ coefficients n L

/-- Assemble the common fields after identifying the target and the
movement list. The grid membership required by the target is derived
from the actual pair in the request. -/
theorem Family.assemble (f : Family c B t us L) (basis : D.A = B)
    (cases : WidthCases c D) (moves : MoveBounds B D.d L D.us)
    (target : (D.x : ℚ) / D.y ∈ GridSolve.widths B →
      InputBounds.TableInput B D.t ((D.x : ℚ) / D.y) ((D.b : ℚ) / D.q) L) :
    Bounds c D L := by
  subst B
  have pair := f.pair cases.pair
  have pos : (D.x : ℚ) / D.y ∈ positions D.A D.d := pair.position
  obtain ⟨mem, ok⟩ := List.mem_filter.mp pos
  have input := target mem
  have law := SpineBudget.backwards_law D.A D.t input.scale.positive
  have cert := SpineBudget.original_input f.rows input law ok D.a
  have dim : n ≤ m := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using input.independent.fintype_card_le_finrank
  have rank := (Regime.runs_iff.mp f.main).rank
  have cut := (SpineBudget.filter_cut ok).2.1
  obtain ⟨dp, dn, ap, an⟩ := cases.depths f.main
  obtain ⟨bn, qp, bs, qs⟩ := cases.margin f
  exact {
    toMoveBounds := moves
    main := f.main
    rows := f.rows
    cols := f.cols
    entries := f.entries
    rank := (by decide : 0 < 4).trans_le rank
    dimension := dim
    full := input.independent
    widths := cases
    depth := ⟨dp, dn⟩
    allowance := ⟨ap, an⟩
    split := (Nat.mul_le_mul_right D.d (by decide : 15 ≤ 16)).trans cut
    valid := pair.positive
    bNonneg := bn
    qPos := qp
    xSize := pair.numer
    ySize := pair.denom
    bSize := bs
    qSize := qs
    positive := input.scale.positive
    fits := input.scale.fits
    marginNonneg := input.marginNonneg
    marginFits := input.marginFits
    wire := input.target.length
    position := pos
    admissible := ok
    original := cert
    raw := fun _ => raw_bounds cert
  }

/-- The same certificate in the variance convention of ListSpine. -/
theorem Bounds.spine (h : Bounds c D L) :
    Original D.A D.t (ListSpine.variance D) ((D.b : ℚ) / D.q) D.d D.a L
      (backwards D.A (ListSpine.variance D)) := by
  rw [variance_eq]
  exact h.original

/-- The first cut is the one from the actual descending request. -/
theorem Bounds.cut (h : Bounds c D L) :
    16*D.d ≤ (ListSpine.pick D).cut.val ∧ 16*D.d ≤ n ∧
    SpineLaw.rank D.A (ListSpine.variance D) ≤ n - 16*D.d :=
  SpineBudget.filter_cut h.spine.allowed

#print axioms WidthCases
#print axioms WidthCases.pair
#print axioms WidthCases.depths
#print axioms WidthCases.margin
#print axioms WidthCases.ratios
#print axioms Bounds
#print axioms Family.assemble
#print axioms Bounds.spine
#print axioms Bounds.cut

end CVPRelease.ListData
