import ExactCVP.ReleaseCleanListCorrection

/-!
# Exact cutoff and final CVP selection

A score threshold is taken only on a nonempty table. The separate final
consumer always emits the success tag, even for an empty candidate list.
Only the nearest-point conclusion requires a witness in the list.
-/

namespace CVPRelease.CleanList

open Spec CVP CVPBase.Distance

variable {p n : ℕ} (A : Basis p n) (t : Fin p → ℚ)

/-- Total coefficient selector. Zero is used only as the empty-list default. -/
def choose (xs : List (Coeff n)) : Coeff n :=
  (Tiny.pick A t xs).getD (fun _ => 0)

@[simp] theorem choose_nil : choose A t [] = 0 := rfl

theorem choose_cons (x : Coeff n) (xs : List (Coeff n)) :
    choose A t (x :: xs) = Candidates.best A t x xs := by
  rw [choose, Tiny.pick_cons]
  rfl

/-- Exact position and tie rule on arbitrary input, with no rank requirement. -/
theorem choose_first {xs : List (Coeff n)} (hne : xs ≠ []) :
    Tiny.pick A t xs = some (choose A t xs) ∧
    ∃ i : ℕ, xs[i]? = some (choose A t xs) ∧
      ∀ (j : ℕ) (y : Coeff n), xs[j]? = some y →
        squared A t (choose A t xs) ≤ squared A t y ∧
        (squared A t (choose A t xs) = squared A t y → i ≤ j) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [choose_cons, Tiny.pick_cons]
    exact ⟨rfl, _, Candidates.best_spec A t x xs⟩

/-- On a hit, the result is the first globally nearest coefficient in
the list. In particular there is no implicit zero competing with the rows. -/
theorem choose_correct {xs : List (Coeff n)} (hit : ∃ z ∈ xs, Nearest A t z) :
    Nearest A t (choose A t xs) ∧
    ∃ i : ℕ, xs[i]? = some (choose A t xs) ∧
      ∀ (j : ℕ) (z : Coeff n), xs[j]? = some z → Nearest A t z → i ≤ j := by
  obtain ⟨z, hz, near⟩ := hit
  obtain ⟨i, hi, best⟩ := (choose_first A t (List.ne_nil_of_mem hz)).2
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have h : Nearest A t (choose A t xs) := fun y => (best j z hj).1.trans (near y)
  exact ⟨h, i, hi, fun k y hy hmin => (best k y hy).2 (le_antisymm (h y) (hmin _))⟩

theorem choose_good {margin : ℚ} {d a : ℕ} {xs : List (Coeff n)}
    (good : Lists.Good A t margin d a xs) :
    choose A t xs ∈ xs ∧ Nearest A t (choose A t xs) := by
  obtain ⟨near, _, pos, _⟩ := choose_correct A t good.2.2.2.2.2.2
  exact ⟨List.mem_of_getElem? pos, near⟩

/-- The fallback is correct exactly when zero itself is nearest. For a
nonempty list the exact success event is a hit in that list. -/
theorem choose_nearest_iff (xs : List (Coeff n)) :
    Nearest A t (choose A t xs) ↔
      (xs = [] ∧ Nearest A t 0) ∨ ∃ z ∈ xs, Nearest A t z := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [choose_cons, show Nearest A t (Candidates.best A t x xs) ↔
      ∃ z ∈ x :: xs, Nearest A t z from Candidates.closest_iff A t x xs]
    simp

/-- Encode the coefficient as a successful reply also on the fallback path. -/
def reply (xs : List (Coeff n)) : List Bool :=
  true :: CVPBase.Encoding.pack ((List.ofFn (choose A t xs)).map Tiny.field)

theorem reply_eq (xs : List (Coeff n)) : reply A t xs = answer (choose A t xs) := by
  rw [reply, Tiny.field_eq]
  rfl

theorem reply_nil : reply A t [] = answer (0 : Coeff n) := reply_eq A t []

/-- The successful bit string identifies the earliest nearest occurrence. -/
theorem reply_correct {xs : List (Coeff n)} (hit : ∃ z ∈ xs, Nearest A t z) :
    ∃ (i : ℕ) (z : Coeff n), xs[i]? = some z ∧ reply A t xs = answer z ∧ Nearest A t z ∧
      ∀ (j : ℕ) (y : Coeff n), xs[j]? = some y → Nearest A t y → i ≤ j := by
  obtain ⟨near, i, found, first⟩ := choose_correct A t hit
  exact ⟨i, _, found, reply_eq A t xs, near, first⟩

theorem reply_good {margin : ℚ} {d a : ℕ} {xs : List (Coeff n)}
    (good : Lists.Good A t margin d a xs) :
    ∃ z ∈ xs, reply A t xs = answer z ∧ Nearest A t z := by
  obtain ⟨mem, near⟩ := choose_good A t good
  exact ⟨_, mem, reply_eq A t xs, near⟩

/-- Closed cutoff from the actual minimum, with no restriction on the margin. -/
def trim (margin : ℚ) (xs : List (Coeff n)) : List (Coeff n) :=
  match Tiny.pick A t xs with
  | none => []
  | some b =>
    let bound := RationalChart.Exact.add (Tiny.score A t b) margin
    xs.filter fun x => decide (Tiny.score A t x ≤ bound)

theorem trim_eq (margin : ℚ) (xs : List (Coeff n)) :
    trim A t margin xs = NearTable.trim A t margin xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [trim, Tiny.pick_cons, RationalChart.Exact.add_eq, Tiny.score_eq, NearTable.trim]

/-- The cutoff is equivalent to comparison with every observed score.
This characterization includes absent minima and negative margins. -/
theorem mem_trim (margin : ℚ) (xs : List (Coeff n)) (x : Coeff n) :
    x ∈ trim A t margin xs ↔ x ∈ xs ∧ ∀ y ∈ xs, squared A t x ≤ squared A t y + margin := by
  rw [trim_eq]
  cases xs with
  | nil => simp [NearTable.trim]
  | cons z zs =>
    simp only [NearTable.trim, List.mem_filter, decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨fun h y hy =>
      h.trans (add_le_add_left (Candidates.best_le A t z zs y hy) _), fun h => ?_⟩
    exact h _ (List.mem_of_getElem? (Candidates.best_spec A t z zs).1)

theorem trim_negative {margin : ℚ} (hm : margin < 0) (xs : List (Coeff n)) :
    trim A t margin xs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨mem, h⟩ := (mem_trim A t margin xs x).mp hx
  exact (not_le_of_gt (add_lt_of_neg_right (squared A t x) hm)) (h x mem)

/-- Reject the whole list on overflow. Equality with the budget is accepted. -/
def checked (a d : ℕ) (xs : List (Coeff n)) : List (Coeff n) :=
  if xs.length ≤ Nat.pow 2 (a + 18*d) then xs else []

theorem checked_eq (a d : ℕ) (xs : List (Coeff n)) :
    checked a d xs = Lists.checked a d xs := rfl

#print axioms choose
#print axioms reply
#print axioms trim
#print axioms checked
#print axioms choose_nil
#print axioms choose_cons
#print axioms choose_first
#print axioms choose_correct
#print axioms choose_good
#print axioms choose_nearest_iff
#print axioms reply_eq
#print axioms reply_nil
#print axioms reply_correct
#print axioms reply_good
#print axioms trim_eq
#print axioms mem_trim
#print axioms trim_negative
#print axioms checked_eq

end CVPRelease.CleanList
