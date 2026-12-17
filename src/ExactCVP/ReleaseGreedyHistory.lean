import ExactCVP.ReleaseGreedyOptimal

/-!
# The joint distribution of the adaptive reply tapes

The history law is a proof device. Mapping it to the replayed state gives
exactly the monadic program law, at each prefix as well as at termination.
-/

namespace CVPRelease.Greedy

open Spec (Basis)
open CVPBase (LLLState)
open SVPBoost (Tape)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost)

variable {m n : ℕ} (A : Basis m n) (x : Tapes n) (i : Fin n) (ys : Tape (n-i.val))

/-- Store a complete batch, retaining all previous entries. -/
def record : Tapes n := Function.update x i ys

theorem replay_record {j : ℕ} (hj : j ≤ i.val) :
    replay A (record x i ys) j = replay A x j := by
  apply replay_congr
  intro a ha
  exact Function.update_of_ne (show a ≠ i from (Fin.ne_of_lt (ha.trans_le hj))) _ _

theorem query_record (a : Fin n) (ha : a.val ≤ i.val) :
    query A (record x i ys) a = query A x a := by
  rw [query, replay_record A x i ys ha, query]

theorem replay_record_succ :
    replay A (record x i ys) (i.val + 1) = advance (replay A x i.val) i ys := by
  rw [replay_succ, replay_record A x i ys le_rfl, record, Function.update_self]

/-- Extend any pointwise condition on the actual pairs of queries and tapes. -/
theorem record_all (P : ∀ a : Fin n, Basis m (n-a.val) → Tape (n-a.val) → Prop)
    (old : ∀ a : Fin n, a.val < i.val → P a (query A x a) (x a))
    (new : P i (query A x i) ys) :
    ∀ a : Fin n, a.val < i.val + 1 →
      P a (query A (record x i ys) a) (record x i ys a) := by
  intro a ha
  have le := Nat.le_of_lt_succ ha
  rw [query_record A x i ys a le, record]
  rcases lt_or_eq_of_le le with lt | eq
  · rw [Function.update_of_ne (show a ≠ i from Fin.ne_of_lt lt)]
    exact old a lt
  · have e : a = i := Fin.ext eq
    subst a
    rw [Function.update_self]
    exact new

noncomputable section

variable (k : ℕ) (S : Program) (T : Cost)

/-- All tapes in chronological order. The unvisited suffix starts empty. -/
def history : ℕ → PMF (Tapes n)
  | 0 => PMF.pure (fun _ => [])
  | j+1 =>
    let p := history j
    if h : j < n then
      p.bind fun u => (batch S T k (query A u ⟨j,h⟩)).map (record u ⟨j,h⟩)
    else p

theorem history_succ :
    history A k S T (i.val + 1) = (history A k S T i.val).bind fun u =>
      (batch S T k (query A u i)).map (record u i) := by
  rw [history, dite_eq_left i.isLt]

/-- Even though the query space need not be finite, only finitely many
whole histories occur for the given input, solver, budget and count. -/
theorem history_finite {j : ℕ} (hj : j ≤ n) : (history A k S T j).support.Finite := by
  induction j with
  | zero => rw [history, PMF.support_pure]; exact Set.finite_singleton _
  | succ j ih =>
    let a : Fin n := ⟨j, hj⟩
    rw [history_succ A a k S T]
    apply SVPBoost.finite_bind _ _ (ih (Nat.le_of_lt hj))
    intro u _
    rw [PMF.support_map]
    exact (SVPBoost.tapes_finite _ _ _ _ (SVPBoost.remaining a.isLt)).image _

theorem prefixLaw_eq_map {j : ℕ} (hj : j ≤ n) :
    prefixLaw A k S T j = (history A k S T j).map (fun u => replay A u j) := by
  induction j with
  | zero => rw [prefixLaw_zero, history, PMF.pure_map]; rfl
  | succ j ih =>
    let a : Fin n := ⟨j, hj⟩
    change prefixLaw A k S T (a.val+1) =
      (history A k S T (a.val+1)).map (fun u => replay A u (a.val+1))
    rw [prefixLaw_succ A k S T a, history_succ A a k S T, ih (Nat.le_of_lt hj),
      PMF.bind_map, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, replay_record_succ, query]
    rfl

theorem law_eq_map :
    law A k S T = (history A k S T n).map (fun u => replay A u n) :=
  prefixLaw_eq_map A k S T le_rfl

theorem mem_law_iff (s : LLLState m n) :
    s ∈ (law A k S T).support ↔ ∃ u ∈ (history A k S T n).support, replay A u n = s := by
  rw [law_eq_map, PMF.mem_support_map_iff]

/-- The query at every reached prefix is legal, including those reached
through arbitrary failure outputs of the guest. -/
theorem prefix_legal (hA : LinearIndependent ℚ A.col)
    {s : LLLState m n} (hs : s ∈ (prefixLaw A k S T i.val).support) :
    0 < n-i.val ∧ LinearIndependent ℚ (Projector.image s.basis i.val).col := by
  rw [prefixLaw_eq_map A k S T i.isLt.le, PMF.mem_support_map_iff] at hs
  obtain ⟨u, _, rfl⟩ := hs
  exact query_legal A u i hA

theorem history_supported {j : ℕ} (hj : j ≤ n)
    (hx : x ∈ (history A k S T j).support) :
    ∀ a : Fin n, a.val < j → x a ∈ (batch S T k (query A x a)).support := by
  induction j generalizing x with
  | zero => intro a ha; exact (Nat.not_lt_zero _ ha).elim
  | succ j ih =>
    let a : Fin n := ⟨j, hj⟩
    rw [history_succ A a k S T, PMF.mem_support_bind_iff] at hx
    obtain ⟨u, hu, hmap⟩ := hx
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hmap
    exact record_all A u a v (fun _ Q zs => zs ∈ (batch S T k Q).support)
      (ih u (Nat.le_of_lt hj) hu) hv

/-- Every list has exactly the requested length and contains only actual
kernel outcomes at its own adaptive query, including any rejections. -/
theorem tape_support (hx : x ∈ (history A k S T n).support) :
    (x i).length = k ∧ ∀ y ∈ x i, y ∈ (decodedCall S T (n-i.val) (query A x i)).support :=
  (SVPBoost.tapes_support (x i)).mp (history_supported A x k S T le_rfl hx i i.isLt)

theorem law_output (hA : LinearIndependent ℚ A.col)
    {s : LLLState m n} (hs : s ∈ (law A k S T).support) : Output A s := by
  obtain ⟨u, _, rfl⟩ := (mem_law_iff A k S T s).mp hs
  exact replay_output A u hA

end

#print axioms record
#print axioms replay_record
#print axioms query_record
#print axioms replay_record_succ
#print axioms record_all
#print axioms history
#print axioms history_succ
#print axioms history_finite
#print axioms prefixLaw_eq_map
#print axioms law_eq_map
#print axioms mem_law_iff
#print axioms prefix_legal
#print axioms history_supported
#print axioms tape_support
#print axioms law_output

end CVPRelease.Greedy
