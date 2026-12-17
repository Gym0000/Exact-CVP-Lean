import ExactCVP.ReleaseTinyLLL

/-! # Stable minimum selection by exact rational squared distance -/

namespace CVPRelease.Tiny

open Spec CVPBase CVPBase.Distance CVP.Candidates

variable {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ)

def score (z : Coeff n) : ℚ :=
  sumQ fun i =>
    let d := subQ (sumQ fun j => mulQ (A i j) (integerQ (z j))) (t i)
    mulQ d d

theorem score_eq (z : Coeff n) : score A t z = squared A t z := by
  simp only [score, sumQ_eq, subQ_eq, integerQ_eq, mulQ_eq, squared, sq]

def minIndex : ℕ × ℚ → ℕ → List ℚ → ℕ
  | p, _, [] => p.1
  | p, i, x :: xs => minIndex (if x < p.2 then (i,x) else p) (i+1) xs

theorem minIndex_eq (p : ℕ × ℚ) (i : ℕ) (xs : List ℚ) :
    minIndex p i xs = (Selection.scan p i xs).1 := by
  induction xs generalizing p i with
  | nil => rfl
  | cons x xs ih =>
    rw [minIndex, Selection.scan, ih]
    rfl

theorem lookup_eq {α : Type} (d : α) (i : ℕ) (l : List α) :
    lookup d i l = l[i]?.getD d := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Score each candidate once. Keep the earliest index on equality. -/
def pick : List (Coeff n) → Option (Coeff n)
  | [] => none
  | a :: xs =>
    let i := minIndex (0, score A t a) 1 (xs.map (score A t))
    some (lookup a i (a :: xs))

theorem position_eq (a : Coeff n) (xs : List (Coeff n)) :
    minIndex (0, score A t a) 1 (xs.map (score A t)) = position A t a xs := by
  rw [minIndex_eq, show score A t = squared A t from funext (score_eq A t)]
  let p := (Selection.firstMin (squared A t a) (xs.map (squared A t))).1
  have ha : Selection.FirstAt (squared A t) (a :: xs) p :=
    Selection.firstAt_by_key _ _ (fun _ _ => Iff.rfl) a xs
  obtain ⟨y, hy, h⟩ := ha
  obtain ⟨hp, hmin⟩ := best_spec A t a xs
  obtain ⟨le₁, first₁⟩ := h _ _ hp
  obtain ⟨le₂, first₂⟩ := hmin p y hy
  exact le_antisymm (first₁ (le_antisymm le₁ le₂)) (first₂ (le_antisymm le₂ le₁))

theorem pick_cons (a : Coeff n) (xs : List (Coeff n)) :
    pick A t (a :: xs) = some (best A t a xs) := by
  rw [pick, position_eq, lookup_eq]
  rfl

#print axioms pick
#print axioms pick_cons

end CVPRelease.Tiny

