import ExactCVP.ReleaseScoreFoldUpdate

/-!
# Chronological selection

The invariant splits the original stream at the winning occurrence.
Every earlier present entry has strictly larger score. Missing entries
stay in the stream, so the split also identifies the original pointer.
-/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {xs ys : List (Reply n)}

/-- The unfiltered replies of the signed calls. -/
def replies (xs : List (Reply n)) : List (Option (Coeff n)) := xs.map value

def First (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) : Reply n → Prop
  | none => ∀ y, some y ∉ xs
  | some x => ∃ l r, xs = l ++ some x :: r ∧
      (∀ y, some y ∈ l → Tiny.score B t x.2 < Tiny.score B t y.2) ∧
      (∀ y, some y ∈ r → Tiny.score B t x.2 ≤ Tiny.score B t y.2)

theorem First.minimal (h : First B t xs (some x)) (hz : some z ∈ xs) :
    Tiny.score B t x.2 ≤ Tiny.score B t z.2 := by
  obtain ⟨l, r, rfl, before, after⟩ := h
  simp only [List.mem_append, List.mem_cons, Option.some.injEq] at hz
  rcases hz with early | rfl | late
  · exact (before z early).le
  · exact le_rfl
  · exact after z late

theorem First.retain (h : First B t xs (some x))
    (keep : ∀ y, c = some y → Tiny.score B t x.2 ≤ Tiny.score B t y.2) :
    First B t (xs ++ [c]) (some x) := by
  obtain ⟨l, r, rfl, before, after⟩ := h
  refine ⟨l, r ++ [c], by simp, before, ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with hr | hc
  · exact after y hr
  · exact keep y (List.mem_singleton.mp hc).symm

theorem First.snoc (h : First B t xs a) (c : Reply n) :
    First B t (xs ++ [c]) (advance B t a c) := by
  cases a with
  | none =>
    cases c with
    | none => simp [advance, First, show ∀ y, some y ∉ xs from h]
    | some z =>
      exact ⟨xs, [], rfl, fun y hy => (h y hy).elim, by simp⟩
  | some x =>
    cases c with
    | none => exact h.retain (by simp)
    | some z =>
      rw [advance]
      split
      · rename_i better
        exact ⟨xs, [], rfl, fun _ hy => better.trans_le (h.minimal hy), by simp⟩
      · rename_i keep
        apply h.retain
        intro y e
        cases e
        exact le_of_not_gt keep

/-- Induction with a processed prefix and an arbitrary remaining suffix. -/
theorem First.fold (h : First B t xs a) (ys : List (Reply n)) :
    First B t (xs ++ ys) (ys.foldl (advance B t) a) := by
  induction ys generalizing xs a with
  | nil => simpa using h
  | cons c ys ih =>
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using ih (h.snoc c)

def bestRow (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) : Reply n :=
  xs.foldl (advance B t) none

theorem first_best (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) :
    First B t xs (bestRow B t xs) :=
  First.fold (xs := []) (a := none) (by simp [First]) xs

/-- A split characterization of Tiny's selected value. -/
theorem pick_split {l r : List (Coeff n)} {v : Coeff n}
    (before : ∀ y ∈ l, Tiny.score B t v < Tiny.score B t y)
    (after : ∀ y ∈ r, Tiny.score B t v ≤ Tiny.score B t y) :
    Tiny.pick B t (l ++ v :: r) = some v := by
  obtain ⟨eq, i, hi, best⟩ := CleanList.choose_first B t
    (xs := l ++ v :: r) (by simp)
  have atV : (l ++ v :: r)[l.length]? = some v := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨le, first⟩ := best _ _ atV
  have ge : squared B t v ≤ squared B t (CleanList.choose B t (l ++ v :: r)) := by
    have mem := List.mem_of_getElem? hi
    rw [← Tiny.score_eq, ← Tiny.score_eq]
    rcases List.mem_append.mp mem with early | mid
    · exact (before _ early).le
    rcases List.mem_cons.mp mid with same | late
    · rw [same]
    · exact after _ late
  have hi' := first (le_antisymm le ge)
  have lo : l.length ≤ i := by
    by_contra! early
    rw [List.getElem?_append_left early] at hi
    have lt := before _ (List.mem_of_getElem? hi)
    rw [Tiny.score_eq, Tiny.score_eq] at lt
    exact lt.not_ge le
  rw [le_antisymm hi' lo] at hi
  exact eq.trans (hi.symm.trans atV)

theorem mem_replies {v : Coeff n} :
    v ∈ (replies xs).filterMap id ↔ ∃ x, some x ∈ xs ∧ x.2 = v := by
  simp only [replies, List.mem_filterMap, List.mem_map, id_eq]
  constructor
  · rintro ⟨_, ⟨(_ | x), hx, rfl⟩, eq⟩
    · cases eq
    · exact ⟨x, hx, Option.some.inj eq⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨some x, hx, rfl⟩, rfl⟩

theorem First.pick (h : First B t xs a) :
    value a = Tiny.pick B t ((replies xs).filterMap id) := by
  cases a with
  | none =>
    have nil : (replies xs).filterMap id = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨x, hx, _⟩ := mem_replies.mp hv
      exact h x hx
    rw [nil]
    rfl
  | some x =>
    obtain ⟨l, r, rfl, before, after⟩ := h
    have eq : (replies (l ++ some x :: r)).filterMap id =
        (replies l).filterMap id ++ x.2 :: (replies r).filterMap id := by
      rw [replies, List.map_append, List.filterMap_append]
      rfl
    rw [eq]
    symm
    apply pick_split
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_replies.mp hv
      exact before y hy
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_replies.mp hv
      exact after y hy

theorem best_pick (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) :
    value (bestRow B t xs) = Tiny.pick B t ((replies xs).filterMap id) :=
  (first_best B t xs).pick

theorem best_choose (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) :
    value (bestRow B t xs) = DenseCoeff.choose B t (replies xs) := best_pick B t xs

theorem advance_none (B : Basis m n) (t : Fin m → ℚ) (c : Reply n) :
    advance B t none c = c := by cases c <;> rfl

theorem advance_combine (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    (value (advance B t a c)).getD 0 = Orient.combine B t (value a) (value c) := by
  cases a <;> cases c
  · rfl
  · rfl
  · rfl
  · rw [advance]
    split <;> simp_all [Orient.combine, value]

theorem Winner.chronological (h : Winner W w B t a s) (past : First B t xs a) :
    readWinner n s = Tiny.pick B t ((replies xs).filterMap id) ∧
    readWinner n s = DenseCoeff.choose B t (replies xs) :=
  ⟨h.read.trans past.pick, h.read.trans past.pick⟩

#print axioms First.minimal
#print axioms First.retain
#print axioms First.snoc
#print axioms First.fold
#print axioms pick_split
#print axioms mem_replies
#print axioms First.pick
#print axioms advance_none
#print axioms first_best
#print axioms best_pick
#print axioms best_choose
#print axioms advance_combine
#print axioms Winner.chronological

end CVPRelease.ScoreFold
