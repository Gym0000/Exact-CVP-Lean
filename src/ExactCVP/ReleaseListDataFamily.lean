import ExactCVP.ReleaseListDataRaw

/-!
# Common inputs for all occurrences in the two trial arrays

A family fixes the replayed matrix and the sampled list. Each request
can choose its own addresses, pair occurrences, target side and tag.
-/

namespace CVPRelease.ListData

open CVP.Parameters (Cost Schedule cold hot labels)
open LinftySVP.Algorithm (Program)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open ForestInput (moving prefixOf)
open GridArgs (height)
open GridSolve (positions)
open InputBounds (W)
open RecPlan (fair)

variable {m n L d k : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {c : Schedule} {S : Program} {U : Cost} {us : List (Coeff n)} {v : Grid.Width}

/-- Each occurrence supplies bounds for its two transmitted integers
as well as membership of the quotient among the accepted positions. -/
structure PairBounds (B : Basis m n) (d L : ℕ) (v : Grid.Width) : Prop where
  positive : 0 < v.1 ∧ 0 < v.2
  numer : v.1.size ≤ W L
  denom : v.2.size ≤ W L
  product : ∀ c : Schedule, (labels c n * v.1).size ≤ W L
  position : (v.1 : ℚ) / v.2 ∈ positions B d

theorem pair_bounds {s : CVPBase.LLLState m n}
    (h : InputBounds.BeforeTables A t s L k) (hv : v ∈ GridSwitch.listAt s.basis d) :
    PairBounds s.basis d L v := by
  have mem : v ∈ FuelRate.scales s.basis d := hv
  obtain ⟨px, py, sx, sy, mul⟩ := FuelRate.actual_pair h (List.mem_filter.mp mem).1
  refine ⟨⟨px, py⟩, sx, sy, mul, ?_⟩
  rw [← GridSolve.decode_eq v]
  exact FuelRate.position mem

/-- The actual number of rows, the numerical count bound and the
binary width bound have different dependence on the split depth. -/
structure MoveBounds (B : Basis m n) (d L : ℕ) (ys : List (Coeff n)) : Prop where
  moveCount : ys.length = Moves.repetitions (height B) d 4
  moveLength : ys.length ≤ W L * 2^(132*d)
  moveWidth : FinishRate.rowWidth ys ≤ correction n L

theorem MoveBounds.nonempty (h : MoveBounds B d L us) : 0 < us.length := by
  rw [h.moveCount]
  exact MoveStream.repetitions_pos ..

/-- Clipping preserves the length also when every service call fails.
In particular the hot prefix is the entire sampled list. -/
theorem sampled_length
    (hu : us ∈ (moving B fair (NetCall.service S U) c 4).support) :
    us.length = Moves.repetitions (height B) (hot c n) 4 := by
  rw [ForestInput.moving_law] at hu
  rw [height, Moves.height_eq]
  exact (RobustNet.sample_support B _ hu).1

theorem movement_bounds (h : InputBounds.Movement B L)
    (hu : us ∈ (moving B fair (NetCall.service S U) c 4).support) (hd : d ≤ hot c n) :
    MoveBounds B d L (prefixOf B d 4 us) := by
  have le : Moves.repetitions (height B) d 4 ≤ us.length :=
    (Moves.repetitions_mono _ _ hd).trans_eq (sampled_length hu).symm
  obtain ⟨count, width⟩ := FinishRate.transmitted h hu d
  refine ⟨?_, count, width⟩
  rw [prefixOf, List.length_take]
  exact min_eq_left le

/-- All data shared by the requests on one path. The only size parameter
besides the original dimensions is the length of the original CVP wire. -/
structure Family (c : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (us : List (Coeff n)) (L : ℕ) : Prop where
  main : Regime.main c n = true
  rows : m ≤ L
  cols : n ≤ L
  entries : m*n + m ≤ L
  tables : InputBounds.Tables B t L
  pair : ∀ {d v}, v ∈ GridSwitch.listAt B d → PairBounds B d L v
  prefixes : ∀ {d}, d ≤ hot c n → MoveBounds B d L (prefixOf B d 4 us)
  whole : prefixOf B (hot c n) 4 us = us

/-- The history is the one that produced the replayed basis. The same
program and clock supply the shared movement draw. -/
theorem family (main : Regime.main c n = true) (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : us ∈ (moving (replay A x n).basis fair (NetCall.service S U) c 4).support) :
    Family c (replay A x n).basis t us (cvpBits A t).length := by
  have h := (InputBounds.all_histories full t hx).2 n
  exact ⟨main, h.original.rows, h.original.cols, h.original.entries, h.tables,
    fun {_ _} => pair_bounds h, fun {_} => movement_bounds h.movement hu,
    List.take_of_length_le (sampled_length hu).le⟩

theorem Family.short (h : Family c B t us L) :
    MoveBounds B (cold c n) L (prefixOf B (cold c n) 4 us) :=
  h.prefixes ((GridArgs.nested c n).1.trans (GridArgs.nested c n).2.1)

theorem Family.long (h : Family c B t us L) : MoveBounds B (hot c n) L us := by
  have whole := h.prefixes (le_refl (hot c n))
  rw [h.whole] at whole
  exact whole

#print axioms PairBounds
#print axioms pair_bounds
#print axioms MoveBounds
#print axioms MoveBounds.nonempty
#print axioms sampled_length
#print axioms movement_bounds
#print axioms Family
#print axioms family
#print axioms Family.short
#print axioms Family.long

end CVPRelease.ListData
