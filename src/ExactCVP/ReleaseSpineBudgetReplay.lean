import ExactCVP.ReleaseSpineBudgetPublic

/-!
# Arbitrary greedy replays and both modes of the actual grid

The tape family is arbitrary. The width of a sampled table is derived
from the pre-sampling fields on the original wire. Neither a favorable
basis event nor any ordering between the two grid scales is needed.
-/

namespace CVPRelease.SpineBudget

open Spec (Basis cvpBits)
open Greedy (Tapes)
open CVP.Parameters (Cost HasRate Schedule Fits cold hot labels table alpha gamma)
open ActualTags (queries tolerance)
open SpineLaw (confidence joint History Rows rank)
open RecPlan (fair)

variable {p n d a L : ℕ} {B A : Basis p n} {t : Fin p → ℚ} {x : Tapes n}
    {q u v : ℚ} {c : Schedule} {ρ δ : ℝ} {F T : Cost}

/-- The very basis used by the full replay, without trimming the tapes. -/
def basis (B : Basis p n) (x : Tapes n) := (Greedy.replay B x n).basis

theorem before (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n) :
    InputBounds.BeforeTables B t (Greedy.replay B x n) (cvpBits B t).length n := by
  have src := InputBounds.input full t
  exact src.beforeTables (src.state x n)

/-- The main numerical assertion for an arbitrary positive accepted
rational, even without membership in the list of grid positions. The
target can also be chosen independently of the preprocessing. -/
theorem replay (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (pos : 0 < q) (ok : GridSolve.allowed (basis B x) d q = true) (a : ℕ) :
    let A := basis B x
    let back := backwards A q
    let L := (cvpBits B t).length
    LinearIndependent ℚ A.col ∧
    (FilterWidths.grid B x).length ≤ FilterWidths.count n L ∧
    GridFilter.fields (FilterWidths.top B t x) (FilterWidths.grid B x) ≤ FilterWidths.width n L ∧
    16*d ≤ (Projector.step A q n).cut.val ∧ rank A q ≤ residual n d ∧
    (∀ y : Fin p → ℚ, Payment A y q d a back) ∧
    Payment A t q d a back ∧ ∀ w : Fin n → Bool,
      Payment A (queries A t w).1 q d a back ∧ Payment A (queries A t w).2 q d a back := by
  intro A back L
  have bounds := FilterWidths.grid_bound full t x
  have universal := fun y => all_histories A y pos ok a
  exact ⟨(Greedy.replay_represents B x full n).independent,bounds.1,bounds.2,
    (filter_cut ok).1,(filter_cut ok).2.2,universal,universal t,fun _ => ⟨universal _,universal _⟩⟩

/-- Every retained integer square, including repeats, gives a valid
cut certificate for its decoded value. -/
theorem from_filter (A : Basis p n) (t : Fin p → ℚ) (a : ℕ) {w : Grid.Width}
    (mem : w ∈ GridFilter.accepted A d (GridRAM.output A)) :
    let q := GridSolve.decode w
    16*d ≤ GridFilter.lower A w ∧ q ∈ GridSolve.positions A d ∧
    Payment A t q d a (backwards A q) := by
  obtain ⟨hq,ok⟩ := List.mem_filter.mp mem
  have pos := GridFilter.positive_decode (GridFilter.grid_positive A _ hq)
  exact ⟨GridFilter.keep_iff.mp ok,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w,hq,rfl⟩,ok⟩,
    all_histories A t pos ok a⟩

theorem filtered (hp : p ≤ L) (tab : InputBounds.Tables A t L)
    (mem : q ∈ GridSolve.positions A d) (a : ℕ) :
    Original A t q RationalChart.Exact.zero d a L (backwards A q) ∧
    ∀ (c : Schedule) (w : Fin n → Bool), ∀ u ∈ GridSolve.widths A,
      Original A (queries A t w).1 q (tolerance c n u) d a L (backwards A q) ∧
      Original A (queries A t w).2 q (tolerance c n u) d a L (backwards A q) := by
  obtain ⟨hq,ok⟩ := List.mem_filter.mp mem
  have first := tab.direct q hq
  have law := fun y => backwards_law A y first.scale.positive
  refine ⟨original_input hp first (law t) ok a,?_⟩
  intro c w u hu
  obtain ⟨left,right⟩ := tab.warm c w u hu q hq
  exact ⟨original_input hp left (law _) ok a,original_input hp right (law _) ok a⟩

theorem replay_filtered (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (mem : q ∈ GridSolve.positions (basis B x) d) (a : ℕ) :
    let A := basis B x
    let L := (cvpBits B t).length
    Original A t q RationalChart.Exact.zero d a L (backwards A q) ∧
    ∀ (c : Schedule) (w : Fin n → Bool), ∀ u ∈ GridSolve.widths A,
      Original A (queries A t w).1 q (tolerance c n u) d a L (backwards A q) ∧
      Original A (queries A t w).2 q (tolerance c n u) d a L (backwards A q) :=
  filtered (before full t x).original.rows (before full t x).tables mem a

/-- The public cold controller, with the original rank exponent
n minus the scheduled label count. -/
theorem cold_request (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (mem : q ∈ GridSolve.positions (basis B x) (cold c n)) (F T : Cost) :
    let A := basis B x
    let L := (cvpBits B t).length
    Priced A t q RationalChart.Exact.zero (cold c n) (n-labels c n) L (backwards A q)
      F T (direct c (perItem F T) n L) :=
  priced (replay_filtered full t x mem (n-labels c n)).1 (Nat.sub_le ..) F T

/-- Both orientations have the one-request hot price separately.
The tag, first scale, and the two samples need no success certificates. -/
theorem hot_request (full : LinearIndependent ℚ B.col) (t : Fin p → ℚ) (x : Tapes n)
    (mem : q ∈ GridSolve.positions (basis B x) (hot c n))
    (hu : u ∈ GridSolve.widths (basis B x)) (w : Fin n → Bool) (F T : Cost) :
    let A := basis B x
    let L := (cvpBits B t).length
    let price := heated c (perItem F T) n L
    Priced A (queries A t w).1 q (tolerance c n u) (hot c n) (table n) L
      (backwards A q) F T price ∧
    Priced A (queries A t w).2 q (tolerance c n u) (hot c n) (table n) L
      (backwards A q) F T price := by
  have le : table n ≤ n := by unfold table; omega
  obtain ⟨left,right⟩ := (replay_filtered full t x mem (table n)).2 c w u hu
  exact ⟨priced left le F T,priced right le F T⟩

/-- No existential choice of a large-rank threshold or a rank-dependent
polynomial. The two prices are explicit binary cost functions. -/
theorem scheduled_rates (fit : Fits c ρ δ) (hf : HasRate F 0) (ht : HasRate T 0) :
    HasRate (direct c (perItem F T)) (1-alpha c) ∧
    HasRate (heated c (perItem F T)) (1-gamma c) ∧
    HasRate (fun n _ => recordLimit n (cold c n)) (1-16*alpha c) ∧
    HasRate (fun n _ => recordLimit n (hot c n)) (1-16*gamma c) ∧
    HasRate (fun n _ => residual n (cold c n) * treeLimit n (cold c n)) 0 ∧
    HasRate (fun n _ => residual n (hot c n) * treeLimit n (hot c n)) 0 :=
  ⟨direct_rate fit (perItem_rate hf ht),hot_rate fit (perItem_rate hf ht),
    (direct_reduction fit).recordLimit_rate,(hot_reduction fit).recordLimit_rate,
    repetitions_rate _,repetitions_rate _⟩

end CVPRelease.SpineBudget
