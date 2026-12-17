import ExactCVP.ReleaseDecode
import ExactCVP.ReleaseProjector
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseFlow

/-!
# Minimum selection on a tape of decoded replies

The only comparisons are an integer zero test and comparisons of rational
squared lengths by cross multiplication. A tie rule sees the incumbent and
the challenger. The fallback is itself a minimum over the unit tuples.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest)
open RationalChart
open Scalar.Fraction (encode)
open CVPBase.Distance (squared)

abbrev Reply (n : ℕ) := Option (Coeff n)
abbrev Tape (n : ℕ) := List (Reply n)
abbrev Tie (n : ℕ) := Coeff n → Coeff n → Bool

variable {m n : ℕ}

/-- The coefficient tuple for a single column. -/
def unit (j : Fin n) : Coeff n := fun i => if i.val = j.val then 1 else 0

/-- A finite zero test, with no equality instance on function spaces. -/
def nonzero (z : Coeff n) : Bool := (List.ofFn z).any fun a => decide (a ≠ 0)

def score (Q : Basis m n) (z : Coeff n) : ℚ :=
  let v := Exact.point Q z
  Exact.dot v v

/-- True selects the challenger on a tie. -/
def duel (Q : Basis m n) (tie : Tie n) (a b : Coeff n) : Coeff n :=
  let x := encode (score Q a)
  let y := encode (score Q b)
  if y.le x then
    if x.le y then (if tie a b then b else a) else b
  else a

def update (Q : Basis m n) (tie : Tie n) (a : Coeff n) : Reply n → Coeff n
  | none => a
  | some b => if nonzero b then duel Q tie a b else a

def scan (Q : Basis m n) (tie : Tie n) (a : Coeff n) (xs : Tape n) : Coeff n :=
  xs.foldl (update Q tie) a

def columns (n : ℕ) : Tape n := List.ofFn fun j : Fin n => some (unit j)

def fallback (Q : Basis m n) (pos : 0 < n) (tie : Tie n) : Coeff n :=
  scan Q tie (unit ⟨0, pos⟩) (columns n)

/-- A left-to-right scan. Rejection and a decoded zero both leave the incumbent alone. -/
def select (Q : Basis m n) (pos : 0 < n) (tie : Tie n) (xs : Tape n) : Coeff n :=
  scan Q tie (fallback Q pos tie) xs

theorem unit_eq (j : Fin n) : unit j = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    simp [unit]
  · rw [Pi.single_eq_of_ne h, unit, ite_eq_right (mt Fin.ext h)]

theorem unit_ne (j : Fin n) : unit j ≠ 0 := by
  rw [unit_eq]
  exact Pi.single_ne_zero_iff.mpr one_ne_zero

theorem nonzero_iff (z : Coeff n) : nonzero z = true ↔ z ≠ 0 := by
  simp only [nonzero, List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩ h
    exact hi (congrFun h i)
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨z i, ⟨i, rfl⟩, hi⟩

variable (Q : Basis m n) (pos : 0 < n) (tie : Tie n)

theorem score_eq (z : Coeff n) : score Q z = squared Q 0 z := by
  simp only [score, Exact.dot_eq, Exact.point_eq, dotProduct, Matrix.mulVec,
    squared, Pi.zero_apply, sub_zero, sq]

theorem duel_spec (a b : Coeff n) :
    (duel Q tie a b = a ∨ duel Q tie a b = b) ∧
    squared Q 0 (duel Q tie a b) ≤ squared Q 0 a ∧
    squared Q 0 (duel Q tie a b) ≤ squared Q 0 b := by
  simp only [duel, Scalar.Fraction.le_eq, decide_eq_true_eq, score_eq]
  split
  · next ba =>
    split
    · next ab =>
      split
      · exact ⟨Or.inr rfl, ba, le_rfl⟩
      · exact ⟨Or.inl rfl, le_rfl, ab⟩
    · exact ⟨Or.inr rfl, ba, le_rfl⟩
  · next h => exact ⟨Or.inl rfl, le_rfl, le_of_not_ge h⟩

/-- The external tie rule is consulted only at equal scores. -/
theorem duel_eq (a b : Coeff n) :
    duel Q tie a b =
      if squared Q 0 b < squared Q 0 a then b
      else if squared Q 0 a < squared Q 0 b then a
      else if tie a b then b else a := by
  simp only [duel, Scalar.Fraction.le_eq, decide_eq_true_eq, score_eq]
  rcases lt_trichotomy (squared Q 0 a) (squared Q 0 b) with lt | eq | gt
  · simp [lt, lt.not_ge, lt.not_gt]
  · simp [eq]
  · simp [gt, gt.le, gt.not_ge]

theorem update_none (a : Coeff n) : update Q tie a none = a := rfl

theorem update_zero (a : Coeff n) : update Q tie a (some 0) = a := by
  simp [update, nonzero_iff]

theorem update_spec (a : Coeff n) (r : Reply n) :
    (update Q tie a r = a ∨ (r = some (update Q tie a r) ∧ update Q tie a r ≠ 0)) ∧
    squared Q 0 (update Q tie a r) ≤ squared Q 0 a ∧
    ∀ z, r = some z → z ≠ 0 → squared Q 0 (update Q tie a r) ≤ squared Q 0 z := by
  cases r with
  | none => exact ⟨Or.inl rfl, le_rfl, by simp⟩
  | some b =>
    by_cases hb : b = 0
    · subst b
      rw [update_zero]
      exact ⟨Or.inl rfl, le_rfl, by simp⟩
    rw [update, ite_eq_left ((nonzero_iff b).mpr hb)]
    obtain ⟨h, ha, hle⟩ := duel_spec Q tie a b
    refine ⟨?_, ha, ?_⟩
    · rcases h with e | e
      · exact Or.inl e
      · rw [e]; exact Or.inr ⟨rfl, hb⟩
    intro z eq _
    exact Option.some.inj eq ▸ hle

/-- Both membership and minimality are retained. No claims are needed about rejected data. -/
structure Minimum (Q : Basis m n) (a : Coeff n) (xs : Tape n) (z : Coeff n) : Prop where
  ne : z ≠ 0
  source : z = a ∨ some z ∈ xs
  initial : squared Q 0 z ≤ squared Q 0 a
  replies : ∀ b, some b ∈ xs → b ≠ 0 → squared Q 0 z ≤ squared Q 0 b

theorem scan_spec (a : Coeff n) (ha : a ≠ 0) (xs : Tape n) :
    Minimum Q a xs (scan Q tie a xs) := by
  induction xs generalizing a with
  | nil => exact ⟨ha, Or.inl rfl, le_rfl, by simp⟩
  | cons r xs ih =>
    obtain ⟨src, le, head⟩ := update_spec Q tie a r
    have hn : update Q tie a r ≠ 0 := src.elim (fun e => e.symm ▸ ha) And.right
    have h := ih _ hn
    change Minimum Q a (r :: xs) (scan Q tie (update Q tie a r) xs)
    refine ⟨h.ne, ?_, h.initial.trans le, ?_⟩
    · rcases h.source with eq | mem
      · rw [eq]
        exact src.imp_right fun e => List.mem_cons.mpr (Or.inl e.1.symm)
      · exact Or.inr (List.mem_cons_of_mem _ mem)
    · intro b hb nb
      rcases List.mem_cons.mp hb with eq | mem
      · exact h.initial.trans (head b eq.symm nb)
      · exact h.replies b mem nb

theorem fallback_spec :
    (∃ j, fallback Q pos tie = unit j) ∧
    ∀ j, squared Q 0 (fallback Q pos tie) ≤ squared Q 0 (unit j) := by
  have h := scan_spec Q tie _ (unit_ne ⟨0, pos⟩) (columns n)
  constructor
  · rcases h.source with e | e
    · exact ⟨_, e⟩
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp e
      exact ⟨j, (Option.some.inj hj).symm⟩
  · intro j
    exact h.replies _ (List.mem_ofFn.mpr ⟨j, rfl⟩) (unit_ne j)

theorem fallback_ne : fallback Q pos tie ≠ 0 := by
  obtain ⟨j, h⟩ := (fallback_spec Q pos tie).1
  rw [h]
  exact unit_ne j

theorem select_spec (xs : Tape n) :
    Minimum Q (fallback Q pos tie) xs (select Q pos tie xs) :=
  scan_spec Q tie _ (fallback_ne Q pos tie) xs

theorem select_column (xs : Tape n) (j : Fin n) :
    squared Q 0 (select Q pos tie xs) ≤ squared Q 0 (Pi.single j 1) := by
  rw [← unit_eq]
  exact (select_spec Q pos tie xs).initial.trans ((fallback_spec Q pos tie).2 j)

theorem select_hit {xs : Tape n} {z : Coeff n} (hz : some z ∈ xs) (hs : Shortest Q z) :
    Shortest Q (select Q pos tie xs) := by
  have h := select_spec Q pos tie xs
  exact ⟨h.ne, fun b hb => (h.replies z hz hs.1).trans (hs.2 b hb)⟩

/-- Even an empty tape can be optimal. This equality accounts for that case. -/
theorem select_shortest_iff (xs : Tape n) :
    Shortest Q (select Q pos tie xs) ↔
      Shortest Q (fallback Q pos tie) ∨ ∃ z, some z ∈ xs ∧ Shortest Q z := by
  have h := select_spec Q pos tie xs
  constructor
  · intro hs
    exact h.source.elim (fun e => Or.inl (e ▸ hs)) (fun mem => Or.inr ⟨_, mem, hs⟩)
  · rintro (hf | ⟨z, hz, hs⟩)
    · exact ⟨h.ne, fun b hb => h.initial.trans (hf.2 b hb)⟩
    · exact select_hit Q pos tie hz hs

#print axioms unit
#print axioms nonzero
#print axioms score
#print axioms duel
#print axioms update
#print axioms scan
#print axioms columns
#print axioms fallback
#print axioms select
#print axioms unit_eq
#print axioms unit_ne
#print axioms nonzero_iff
#print axioms duel_spec
#print axioms update_none
#print axioms update_zero
#print axioms update_spec
#print axioms scan_spec
#print axioms fallback_ne
#print axioms select_hit
#print axioms score_eq
#print axioms duel_eq
#print axioms fallback_spec
#print axioms select_spec
#print axioms select_column
#print axioms select_shortest_iff

end CVPRelease.SVPBoost
