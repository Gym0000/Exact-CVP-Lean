import ExactCVP.ReleaseMixedRadixDecode

/-!
# Exhaustive stable selection without a candidate table

Clear the rectangular problem with a single positive common denominator.
Each code is decoded once, scored once and kept only on strict improvement.
The accumulator retains the vector as well as its code and integer score.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase CVPBase.Distance
open Tiny (leafCount Table)

variable {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)

def scale : ℕ :=
  (List.ofFn fun i => CenterBits.dotDen (t i) (A i)).foldr (· * ·) 1

def residual (D : ℕ) (z : Coeff n) (i : Fin m) : ℤ :=
  (List.ofFn fun j => clear D (A i j) * z j).foldr (· + ·) 0 - clear D (t i)

def score (D : ℕ) (z : Coeff n) : ℤ :=
  (List.ofFn fun i => let r := residual A t D z i; r * r).foldr (· + ·) 0

theorem scale_eq : scale A t = denominator A t := by
  unfold scale
  rw [← List.prod_eq_foldr, List.prod_ofFn]
  simp only [CenterBits.dotDen_eq, denominator]

theorem residual_eq (D : ℕ) (z : Coeff n) (i : Fin m) :
    residual A t D z i = (∑ j, clear D (A i j) * z j) - clear D (t i) := by
  exact congrArg (· - clear D (t i)) List.sum_ofFn

theorem score_eq (z : Coeff n) : score A t (scale A t) z = key A t z := by
  unfold score
  rw [← List.sum_eq_foldr, List.sum_ofFn]
  simp only [residual_eq, scale_eq, key, sq]

structure Winner (n : ℕ) where
  index : ℕ
  value : ℤ
  vector : Coeff n

def record (D : ℕ) (i : ℕ) : Winner n :=
  let x := decode A t g i
  ⟨i, score A t D x, x⟩

/-- Starting at code i, process exactly the requested number of codes. -/
def scan (D : ℕ) : ℕ → ℕ → Winner n → Winner n
  | 0, _, p => p
  | r+1, i, p =>
    let q := record A t g D i
    scan D r (i+1) (if q.value < p.value then q else p)

def winner : Winner n :=
  let D := scale A t
  scan A t g D (leafCount n - 1) 1 (record A t g D 0)

def best : Coeff n := (winner A t g).vector

/-- The streaming state is consistent at every stopping time. -/
theorem scan_eq (r i : ℕ) (p : Winner n) (hp : p.vector = decode A t g p.index) :
    let s := Selection.scan (p.index, p.value) i
      ((List.range' i r).map fun j => key A t (decode A t g j))
    scan A t g (scale A t) r i p = ⟨s.1, s.2, decode A t g s.1⟩ := by
  induction r generalizing i p with
  | zero => simp only [List.range'_zero, List.map_nil, Selection.scan, scan, ← hp]
  | succ r ih =>
    simp only [scan, List.range'_succ, List.map_cons, Selection.scan, Selection.update,
      record, score_eq]
    split
    · exact ih (i+1) ⟨i, key A t (decode A t g i), decode A t g i⟩ rfl
    · exact ih (i+1) p hp

def rest : List (Coeff n) :=
  (List.range' 1 (leafCount n - 1)).map (decode A t g)

theorem leaves_cons : leaves A t g = decode A t g 0 :: rest A t g := by
  unfold leaves rest
  have e : List.range (leafCount n) = 0 :: List.range' 1 (leafCount n - 1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos (count_pos n), List.range_succ_eq_map]
    rw [List.range'_eq_map_range]
    simp only [Nat.pred_eq_sub_one, Nat.add_comm 1]
  rw [e, List.map_cons]

theorem winner_eq :
    let s := Selection.firstMin (key A t (decode A t g 0)) ((rest A t g).map (key A t))
    winner A t g = ⟨s.1, s.2, decode A t g s.1⟩ := by
  rw [winner, scan_eq _ _ _ _ _ _ rfl]
  simp only [record, score_eq, rest, List.map_map, Function.comp_def, Selection.firstMin]

theorem get_leaves (i : ℕ) (hi : i < leafCount n) :
    (leaves A t g)[i]? = some (decode A t g i) := by
  rw [leaves_eq, decode_at _ _ _ hi]

/-- First minimum in the sense of the public squared-distance selector. -/
theorem best_eq :
    best A t g = CVP.Candidates.best A t (decode A t g 0) (rest A t g) := by
  let u := CVP.Candidates.position A t (decode A t g 0) (rest A t g)
  have found : (leaves A t g)[u]? =
      some (CVP.Candidates.best A t (decode A t g 0) (rest A t g)) := by
    rw [leaves_cons]
    exact (CVP.Candidates.best_spec ..).1
  have hu := (List.getElem?_eq_some_iff.mp found).choose
  rw [length_leaves] at hu
  rw [best, winner_eq]
  exact Option.some.inj ((get_leaves A t g u hu).symm.trans found)

theorem pick_eq : Tiny.pick A t (leaves A t g) = some (best A t g) := by
  rw [leaves_cons, Tiny.pick_cons, best_eq]

theorem pick_explore :
    Tiny.pick A t (Tiny.explore A t g n (fun _ => 0)).leaves = some (best A t g) := by
  rw [← leaves_eq, pick_eq]

/-- Quantifies the winning index, its exact score and the direction of tie breaking. -/
theorem first_min :
    let p := winner A t g
    p.index < leafCount n ∧ p.vector = decode A t g p.index ∧
      p.value = key A t p.vector ∧
      ∀ u < leafCount n, squared A t p.vector ≤ squared A t (decode A t g u) ∧
        (squared A t p.vector = squared A t (decode A t g u) → p.index ≤ u) := by
  let p := winner A t g
  have hi : p.index = CVP.Candidates.position A t (decode A t g 0) (rest A t g) := by
    unfold p
    rw [winner_eq]
    rfl
  have h := CVP.Candidates.best_spec A t (decode A t g 0) (rest A t g)
  rw [← leaves_cons, ← hi, ← best_eq] at h
  have hu := (List.getElem?_eq_some_iff.mp h.1).choose
  rw [length_leaves] at hu
  have hv : p.vector = decode A t g p.index :=
    Option.some.inj (h.1.symm.trans (get_leaves A t g p.index hu))
  refine ⟨hu, hv, ?_, fun u hcode => h.2 u _ (get_leaves A t g u hcode)⟩
  have hh := (Selection.firstMin_spec (key A t (decode A t g 0))
    ((rest A t g).map (key A t))).1
  rw [← List.map_cons, ← leaves_cons, List.getElem?_map] at hh
  change Option.map _ ((leaves A t g)[CVP.Candidates.position A t _ _]?) = _ at hh
  rw [← hi, h.1, Option.map_some] at hh
  change p.value = key A t (best A t g)
  exact (congrArg Winner.value (winner_eq A t g)).trans (Option.some.inj hh).symm

#print axioms scale
#print axioms score
#print axioms scan
#print axioms winner
#print axioms best
#print axioms scale_eq
#print axioms residual_eq
#print axioms score_eq
#print axioms scan_eq
#print axioms leaves_cons
#print axioms winner_eq
#print axioms get_leaves
#print axioms best_eq
#print axioms pick_eq
#print axioms first_min
#print axioms pick_explore

end CVPRelease.MixedRadix
