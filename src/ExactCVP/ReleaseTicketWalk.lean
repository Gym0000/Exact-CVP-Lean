import ExactCVP.ReleaseTicketBranch

/-! The half-open interval and the ordered list of records inspected.
The budget bounds the proof recursion. The RAM tests only its current gap. -/

namespace CVPRelease.Ticket

variable {N base t lo hi d : ℕ} {p : Fin N → ℕ} {i : Fin N}

/-- The strict upper bound may coincide with the excluded endpoint. -/
structure Bracket (p : Fin N → ℕ) (t lo hi : ℕ) : Prop where
  lower : lo ≤ index p t
  upper : index p t ≤ hi
  endOK : hi ≤ N

theorem Bracket.initial (p : Fin N → ℕ) (t : ℕ) : Bracket p t 0 N :=
  ⟨Nat.zero_le _, index_le p t, le_rfl⟩

theorem Bracket.next (a : Bracket p t lo hi) (sorted : Monotone p)
    (i : Fin N) :
    Bracket p t (nextLo p t lo i) (nextHi p t hi i) := by
  by_cases choose : t < p i
  · simp only [nextLo, nextHi, ite_eq_left choose]
    exact ⟨a.lower, (index_le_iff sorted i).mpr choose, i.isLt.le⟩
  · simp only [nextLo, nextHi, ite_eq_right choose]
    exact ⟨(index_gt_iff sorted i).mpr (le_of_not_gt choose), a.upper, a.endOK⟩

theorem gap_halves (p : Fin N → ℕ) (t : ℕ) (hm : mid lo hi = i.val) :
    nextHi p t hi i - nextLo p t lo i ≤ (hi-lo)/2 := by
  unfold mid at hm
  unfold nextLo nextHi
  split <;> omega

theorem gap_lt_pow (p : Fin N → ℕ) (t : ℕ) (hm : mid lo hi = i.val)
    (small : hi-lo < 2^(d+1)) : nextHi p t hi i - nextLo p t lo i < 2^d := by
  rw [pow_succ] at small
  exact lt_of_le_of_lt (gap_halves p t hm) (by omega)

/-- A specification of the exact sequence of midpoint indices for a budget of
`d` probes. Each recursive call discards the probed record. The explicit check
that the midpoint is a record keeps this specification computable without
using a correctness theorem to construct a finite index. -/
def walk (p : Fin N → ℕ) (t : ℕ) : ℕ → ℕ → ℕ → List (Fin N)
  | 0, _, _ => []
  | d+1, lo, hi =>
    if h : lo < hi ∧ hi ≤ N ∧ mid lo hi < N then
      let j : Fin N := ⟨mid lo hi, h.2.2⟩
      j :: walk p t d (nextLo p t lo j) (nextHi p t hi j)
    else []

theorem walk_step (p : Fin N → ℕ) (t d : ℕ) (active : lo < hi) (endOK : hi ≤ N)
    (hm : mid lo hi = i.val) :
    walk p t (d+1) lo hi = i :: walk p t d (nextLo p t lo i) (nextHi p t hi i) := by
  rw [walk, dite_eq_left ⟨active, endOK, (mid_bounds active).2.trans_le endOK⟩]
  have eq : (⟨mid lo hi, (mid_bounds active).2.trans_le endOK⟩ : Fin N) = i :=
    Fin.ext hm
  simp only [eq]

theorem walk_closed (p : Fin N → ℕ) (t d lo : ℕ) : walk p t d lo lo = [] := by
  cases d <;> simp [walk]

theorem walk_length (p : Fin N → ℕ) (t d lo hi : ℕ) : (walk p t d lo hi).length ≤ d := by
  induction d generalizing lo hi with
  | zero => simp [walk]
  | succ d ih =>
    rw [walk]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

theorem walk_mem (h : i ∈ walk p t d lo hi) : lo ≤ i.val ∧ i.val < hi := by
  induction d generalizing lo hi with
  | zero => simp [walk] at h
  | succ d ih =>
    by_cases ok : lo < hi ∧ hi ≤ N ∧ mid lo hi < N
    · let j : Fin N := ⟨mid lo hi, ok.2.2⟩
      rw [walk_step p t d ok.1 ok.2.1 (i := j) rfl, List.mem_cons] at h
      have limits : lo ≤ j.val ∧ j.val < hi := mid_bounds ok.1
      rcases h with rfl | h
      · exact limits
      have inner := ih h
      unfold nextLo nextHi at inner
      split at inner <;> omega
    · simp [walk, ok] at h

theorem walk_nodup (p : Fin N → ℕ) (t d lo hi : ℕ) : (walk p t d lo hi).Nodup := by
  induction d generalizing lo hi with
  | zero => simp [walk]
  | succ d ih =>
    by_cases ok : lo < hi ∧ hi ≤ N ∧ mid lo hi < N
    · let j : Fin N := ⟨mid lo hi, ok.2.2⟩
      rw [walk_step p t d ok.1 ok.2.1 (i := j) rfl, List.nodup_cons]
      refine ⟨fun h => ?_, ih _ _⟩
      have inner := walk_mem h
      unfold nextLo nextHi at inner
      split at inner <;> omega
    · simp [walk, ok]

/-- Ordered list of all actual probes for a complete call. -/
def visits (p : Fin N → ℕ) (t : ℕ) := walk p t (fuel N) 0 N

theorem visits_length (hne : 0 < N) (p : Fin N → ℕ) (t : ℕ) :
    1 ≤ (visits p t).length ∧ (visits p t).length ≤ fuel N := by
  refine ⟨?_, walk_length ..⟩
  simp [visits, fuel, walk, hne, (mid_bounds hne).2]

/-- Each visited index contributes just one indirect load. -/
def loadLog (base : ℕ) (p : Fin N → ℕ) (js : List (Fin N)) : Reads :=
  js.map fun j => (base+j.val, (p j : ℤ))

theorem distinct_addresses (base : ℕ) (p : Fin N → ℕ) (t : ℕ) :
    ((loadLog base p (visits p t)).map Prod.fst).Nodup := by
  rw [loadLog, List.map_map]
  apply List.Nodup.map _ (walk_nodup p t (fuel N) 0 N)
  intro i j eq
  exact Fin.ext (Nat.add_left_cancel (show base+i.val = base+j.val from eq))

/-- Test, probe, branch, back edge and a final three-instruction exit. -/
def loopTicks (p : Fin N → ℕ) (t : ℕ) : List (Fin N) → ℕ
  | [] => 3
  | j :: js => 1 + (5 + branchTicks p t j) + 2 + loopTicks p t js

theorem loopTicks_bounds (p : Fin N → ℕ) (t : ℕ) (js : List (Fin N)) :
    3 + 11 * js.length ≤ loopTicks p t js ∧ loopTicks p t js ≤ 3 + 13 * js.length := by
  induction js with
  | nil => simp [loopTicks]
  | cons j js ih =>
    rw [loopTicks, List.length_cons, branchTicks]
    split <;> omega

/-- Exact tick count for the fixed fragment, including its five setup instructions. -/
def ticks (p : Fin N → ℕ) (t : ℕ) := 5 + loopTicks p t (visits p t)

/-- A right turn, including equality with a cumulative weight, costs two extra ticks. -/
theorem ticks_eq (p : Fin N → ℕ) (t : ℕ) :
    ticks p t = 8 + 11 * (visits p t).length +
      2 * ((visits p t).filter fun i => decide (p i ≤ t)).length := by
  unfold ticks
  induction visits p t with
  | nil => simp [loopTicks]
  | cons i js ih =>
    by_cases left : t < p i
    · simp [loopTicks, branchTicks, left, not_le.mpr left]
      omega
    · simp [loopTicks, branchTicks, left, le_of_not_gt left]
      omega

def budget (N : ℕ) := 8 + 13 * fuel N

theorem ticks_le (p : Fin N → ℕ) (t : ℕ) : ticks p t ≤ budget N := by
  have count : (visits p t).length ≤ fuel N := walk_length ..
  have bound := (loopTicks_bounds p t (visits p t)).2
  unfold ticks budget
  omega

end CVPRelease.Ticket
