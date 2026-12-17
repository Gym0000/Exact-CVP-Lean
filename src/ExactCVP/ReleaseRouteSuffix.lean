import ExactCVP.ReleaseRouteWord

/-!
# Consuming packed routes through the tree

The schedule fixes the number of remaining digits. The packed word alone
cannot distinguish a final zero digit from the end of a route.
-/

namespace CVPRelease.RouteSuffix

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream

/-- Each division removes one digit, with the empty code fixed at zero. -/
theorem drop_code {N : ℕ} (xs : List (Digit N)) (k : ℕ) :
    (RouteWord.next N)^[k] (RouteWord.code xs) = RouteWord.code (xs.drop k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← List.drop_drop]
    cases xs.drop k with
    | nil => exact Nat.zero_div _
    | cons a ds => exact RouteWord.consume a ds

theorem exhausted {N : ℕ} (xs : List (Digit N)) (k : ℕ) (hk : xs.length ≤ k) :
    (RouteWord.next N)^[k] (RouteWord.code xs) = 0 := by
  rw [drop_code, List.drop_eq_nil_of_le hk]
  rfl

/-- At a common height, word equality compares the full ordered suffixes. -/
theorem same_tail {N : ℕ} (xs ys : List (Digit N)) (k : ℕ) (h : xs.length = ys.length) :
    (RouteWord.next N)^[k] (RouteWord.code xs) = (RouteWord.next N)^[k] (RouteWord.code ys) ↔
      xs.drop k = ys.drop k := by
  rw [drop_code, drop_code]
  exact RouteWord.code_eq (by rw [List.length_drop, List.length_drop, h])

/-- The singleton zero digit and the empty route both pack to zero. -/
theorem length_matters :
    ∃ xs ys : List (Digit 1), xs.length ≠ ys.length ∧ RouteWord.code xs = RouteWord.code ys :=
  ⟨[], [(0, false)], by decide, rfl⟩

/-- At a live position, only the current side is removed from the label. -/
theorem split_drop {N : ℕ} (xs : List (Digit N)) (k : ℕ) (hk : k < xs.length) :
    RouteWord.label ((RouteWord.next N)^[k] (RouteWord.code xs)) =
        xs[k].1.val + N * RouteWord.code (xs.drop (k + 1)) ∧
      RouteWord.side ((RouteWord.next N)^[k] (RouteWord.code xs)) = xs[k].2 := by
  rw [drop_code, List.drop_eq_getElem_cons hk]
  exact RouteWord.split _ _

/-- Equal labels retain the current group and every later digit, including sides. -/
theorem same_label {N : ℕ} (xs ys : List (Digit N)) (k : ℕ) (h : xs.length = ys.length)
    (hk : k < xs.length) :
    RouteWord.label ((RouteWord.next N)^[k] (RouteWord.code xs)) =
      RouteWord.label ((RouteWord.next N)^[k] (RouteWord.code ys)) ↔
      xs[k].1 = (ys[k]'(hk.trans_eq h)).1 ∧ xs.drop (k + 1) = ys.drop (k + 1) := by
  rw [drop_code, drop_code, List.drop_eq_getElem_cons hk,
    List.drop_eq_getElem_cons (hk.trans_eq h)]
  exact RouteWord.label_eq _ _ (by rw [List.length_drop, List.length_drop, h])

/-- Consuming exactly the inner path leaves just the root digit. -/
theorem route_root {N : ℕ} {α : Type} (x : Record N α) :
    (RouteWord.next N)^[x.inner.length] (RouteWord.route x) = RouteWord.code [x.rootDigit] := by
  rw [RouteWord.route, drop_code, List.drop_left]

/-- The root exposes its group and side, then the route is exhausted. -/
theorem root_fields {N : ℕ} {α : Type} (x : Record N α) :
    let w := (RouteWord.next N)^[x.inner.length] (RouteWord.route x)
    RouteWord.label w = x.rootDigit.1.val ∧ RouteWord.side w = x.rootDigit.2 ∧
      RouteWord.next N w = 0 := by
  rw [route_root]
  have hs := RouteWord.split x.rootDigit []
  have hz : RouteWord.code (N := N) [] = 0 := rfl
  rw [hz, Nat.mul_zero, Nat.add_zero] at hs
  exact ⟨hs.1, hs.2, RouteWord.consume x.rootDigit []⟩

end CVPRelease.RouteSuffix
