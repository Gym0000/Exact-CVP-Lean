import ExactCVP.ReleaseSplitBlocks

/-!
# Fresh trials and selection with aborts

A scheduled draw is performed even when a previous candidate already has
minimum score. The event used for success can concern just one position of
the list. The selection lemmas impose no conditions on the other replies.
-/

namespace CVPRelease.Split

variable {ι α β : Type}

/-- Earlier candidates win ties. An abort never displaces a candidate. -/
def prefer (key : α → ℤ) : Option α → Option α → Option α
  | none, y => y
  | some x, none => some x
  | some x, some y => if key x ≤ key y then some x else some y

/-- The running minimum among actual candidates, with an explicit empty case. -/
def best (key : α → ℤ) (xs : List (Option α)) : Option α :=
  xs.foldr (prefer key) none

/-- Use the original fallback point only if every trial aborted. -/
def select (key : α → ℤ) (fallback : α) (xs : List (Option α)) : α :=
  (best key xs).getD fallback

variable (key : α → ℤ) (fallback : α)

theorem prefer_tie {x y : α} (tie : key x = key y) :
    prefer key (some x) (some y) = some x :=
  ite_eq_left tie.le

theorem best_none_iff (xs : List (Option α)) :
    best key xs = none ↔ ∀ x ∈ xs, x = none := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    change prefer key x (best key xs) = none ↔ _
    rw [List.forall_mem_cons, ← ih]
    cases x with
    | none => simp [prefer]
    | some x =>
      cases best key xs with
      | none => simp [prefer]
      | some y => by_cases h : key x ≤ key y <;> simp [prefer, h]

theorem select_abort {xs : List (Option α)} (abort : ∀ x ∈ xs, x = none) :
    select key fallback xs = fallback := by
  rw [select, (best_none_iff key xs).mpr abort]
  rfl

theorem best_mem {xs : List (Option α)} {p : α} (eq : best key xs = some p) :
    some p ∈ xs := by
  induction xs with
  | nil => cases eq
  | cons x xs ih =>
    change prefer key x (best key xs) = some p at eq
    rw [List.mem_cons]
    cases x with
    | none => exact .inr (ih eq)
    | some x =>
      cases e : best key xs with
      | none =>
        rw [e] at eq
        exact .inl eq.symm
      | some y =>
        rw [e, prefer] at eq
        split at eq
        · exact .inl eq.symm
        · exact .inr (ih (e.trans eq))

/-- No fabricated candidate, even if the fallback would have a lower key. -/
theorem select_mem {xs : List (Option α)} {p : α} (hp : some p ∈ xs) :
    some (select key fallback xs) ∈ xs := by
  unfold select
  cases e : best key xs with
  | none => cases (best_none_iff key xs).mp e _ hp
  | some y => exact best_mem key e

theorem best_le {xs : List (Option α)} {p : α} (hp : some p ∈ xs) :
    ∃ y, best key xs = some y ∧ key y ≤ key p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change ∃ y, prefer key x (best key xs) = some y ∧ _
    rcases List.mem_cons.mp hp with rfl | tail
    · cases best key xs with
      | none => exact ⟨p, rfl, le_rfl⟩
      | some y =>
        by_cases h : key p ≤ key y
        · exact ⟨p, ite_eq_left h, le_rfl⟩
        · exact ⟨y, ite_eq_right h, le_of_not_ge h⟩
    · obtain ⟨y, hy, hle⟩ := ih tail
      rw [hy]
      cases x with
      | none => exact ⟨y, rfl, hle⟩
      | some z =>
        by_cases h : key z ≤ key y
        · exact ⟨z, ite_eq_left h, h.trans hle⟩
        · exact ⟨y, ite_eq_right h, hle⟩

/-- Arbitrary replies, including ties and nonminimal points, can occur on both
sides of the distinguished candidate. -/
theorem select_le {xs : List (Option α)} {p : α} (hp : some p ∈ xs) :
    key (select key fallback xs) ≤ key p := by
  obtain ⟨y, hy, hle⟩ := best_le key hp
  rw [select, hy]
  exact hle

noncomputable section

/-- One new draw per schedule entry. The tail kernel ignores the preceding
outcome, including when two entries have identical distributions. -/
def drawAll (f : ι → PMF α) : List ι → PMF (List α)
  | [] => PMF.pure []
  | i :: is => (f i).bind fun x => (drawAll f is).map (List.cons x)

variable (f : ι → PMF α)

theorem drawAll_map (g : α → β) (is : List ι) :
    (drawAll f is).map (List.map g) = drawAll (fun i => (f i).map g) is := by
  induction is with
  | nil => rw [drawAll, drawAll, PMF.pure_map, List.map_nil]
  | cons i is ih =>
    rw [drawAll, PMF.map_bind, drawAll, PMF.bind_map, ← ih]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [PMF.map_comp, Function.comp_def, List.map_cons]

/-- Each slot has precisely its own marginal, regardless of the rest of the list. -/
theorem drawAll_slot {is : List ι} {n : ℕ} {i : ι} (hi : is[n]? = some i) :
    (drawAll f is).map (fun xs => xs[n]?) = (f i).map some := by
  induction is generalizing n with
  | nil => simp at hi
  | cons j is ih =>
    rw [drawAll, PMF.map_bind]
    cases n with
    | zero =>
      obtain rfl := Option.some.inj hi
      simp only [PMF.map_comp, Function.comp_def, List.getElem?_cons_zero]
      exact congrArg (PMF.bind _) (funext fun x => PMF.map_const _ (some x))
    | succ n =>
      simp only [PMF.map_comp, Function.comp_def, List.getElem?_cons_succ, PMF.bind_const]
      exact ih hi

/-- The mass of a particular answer in one slot lower-bounds the event of
seeing it somewhere. This loses no factor depending on the schedule length. -/
theorem drawAll_hit {is : List ι} {i : ι} (hi : i ∈ is) (x : α) :
    f i x ≤ (drawAll f is).toOuterMeasure {xs | x ∈ xs} := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hi
  have slot := congrArg (fun p : PMF (Option α) => p.toOuterMeasure {some x})
    (drawAll_slot f hn)
  simp only [PMF.toOuterMeasure_map_apply] at slot
  have pre : (some : α → Option α) ⁻¹' {some x} = {x} := by ext y; simp
  rw [pre, PMF.toOuterMeasure_apply_singleton] at slot
  rw [← slot]
  exact (drawAll f is).toOuterMeasure.mono fun _ h => List.mem_of_getElem? h

theorem drawAll_support {is : List ι} {xs : List α} :
    xs ∈ (drawAll f is).support ↔ List.Forall₂ (fun i x => x ∈ (f i).support) is xs := by
  induction is generalizing xs with
  | nil => simp [drawAll]
  | cons i is ih =>
    rw [drawAll, PMF.mem_support_bind_iff]
    constructor
    · rintro ⟨x, hx, tail⟩
      obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp tail
      exact .cons hx (ih.mp hy)
    · intro rel
      cases rel with
      | cons h t => exact ⟨_, h, (PMF.mem_support_map_iff ..).mpr ⟨_, ih.mpr t, rfl⟩⟩

/-- Exact product law, with multiplicity even for repeated calls. -/
theorem drawAll_mass (is : List ι) (xs : List α) (len : is.length = xs.length) :
    drawAll f is xs = (List.zipWith (fun i x => f i x) is xs).prod := by
  induction is generalizing xs with
  | nil =>
    cases xs with
    | nil => exact PMF.pure_apply_self _
    | cons => contradiction
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [drawAll, PMF.bind_apply, tsum_eq_single x, PMF.map_apply, tsum_eq_single xs]
      · rw [ite_eq_left rfl, List.zipWith_cons_cons, List.prod_cons,
          ih xs (Nat.succ.inj len)]
      · intro ys h
        exact ite_eq_right fun e => h (List.cons.inj e).2.symm
      · intro y h
        have miss : x :: xs ∉ ((drawAll f is).map (List.cons y)).support := by
          intro hy
          obtain ⟨_, _, eq⟩ := (PMF.mem_support_map_iff ..).mp hy
          exact h (List.cons.inj eq).1
        rw [(PMF.apply_eq_zero_iff ..).mpr miss, mul_zero]

end

#print axioms prefer
#print axioms best
#print axioms select
#print axioms prefer_tie
#print axioms best_none_iff
#print axioms select_mem
#print axioms select_le
#print axioms drawAll_map
#print axioms drawAll_slot
#print axioms drawAll_hit
#print axioms drawAll_support
#print axioms drawAll_mass

end CVPRelease.Split
