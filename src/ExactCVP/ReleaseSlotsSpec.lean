import ExactCVP.ReleaseGroups

/-!
# First offsets in key order

All counts are over the original identifiers. The model is independent of the
permutation presented to the sorter and depends on no bound on the key space.
-/

open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace CVPRelease.Slots

variable {u c d k : ℕ} {f : Fin u → ℕ} {ys xs : List (Fin u)} {i j : Fin u}

/-- Number of original records with key strictly below the threshold. -/
def below (f : Fin u → ℕ) (c : ℕ) : ℕ :=
  ((List.finRange u).filter fun i => decide (f i < c)).length

/-- Size of the stable filter for a key, including zero for an absent key. -/
def multiplicity (f : Fin u → ℕ) (c : ℕ) : ℕ := (Pilot.B.ids f c).length

/-- The address-independent dictionary value for original identifier `i`. -/
def home (f : Fin u → ℕ) (i : Fin u) : ℕ := below f (f i)

theorem below_perm (perm : xs.Perm (List.finRange u)) (f : Fin u → ℕ) (c : ℕ) :
    below f c = (xs.filter fun i => decide (f i < c)).length :=
  (perm.filter _).length_eq.symm

theorem multiplicity_perm (perm : xs.Perm (List.finRange u)) (f : Fin u → ℕ) (c : ℕ) :
    multiplicity f c = (xs.filter fun i => f i == c).length :=
  (perm.filter _).length_eq.symm

theorem below_le (f : Fin u → ℕ) (c : ℕ) : below f c ≤ u := by
  unfold below
  exact (List.length_filter_le _ _).trans List.length_finRange.le

theorem below_mono (f : Fin u → ℕ) (le : c ≤ d) : below f c ≤ below f d := by
  unfold below
  generalize List.finRange u = l
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    by_cases h : f x < c
    · simpa [h, h.trans_le le] using ih
    · by_cases h' : f x < d
      · simp [h, h']; omega
      · simpa [h, h'] using ih

theorem below_succ (f : Fin u → ℕ) (c : ℕ) :
    below f (c+1) = below f c + multiplicity f c := by
  unfold below multiplicity Pilot.B.ids
  generalize List.finRange u = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [Nat.lt_succ_iff] at ih ⊢
    rcases lt_trichotomy (f x) c with lt | eq | gt
    · simp [lt, lt.le, ne_of_lt lt, ih]; omega
    · simp [eq, ih, Nat.add_assoc]
    · simp [not_lt.mpr gt.le, not_le.mpr gt, ne_of_gt gt, ih]

theorem multiplicity_pos (f : Fin u → ℕ) (i : Fin u) : 0 < multiplicity f (f i) := by
  apply List.length_pos_of_mem (a := i)
  simp [Pilot.B.ids]

theorem home_bound (f : Fin u → ℕ) (i : Fin u) : home f i + multiplicity f (f i) ≤ u := by
  rw [home, ← below_succ]
  exact below_le _ _

theorem home_lt (f : Fin u → ℕ) (i : Fin u) : home f i < u := by
  have := home_bound f i
  have := multiplicity_pos f i
  omega

theorem ordered_intervals (lt : f i < f j) : home f i + multiplicity f (f i) ≤ home f j := by
  rw [home, ← below_succ, home]
  exact below_mono f lt

theorem home_strict (lt : f i < f j) : home f i < home f j := by
  have := ordered_intervals lt
  have := multiplicity_pos f i
  omega

theorem home_eq_iff (f : Fin u → ℕ) (i j : Fin u) : home f i = home f j ↔ f i = f j := by
  constructor
  · intro eq
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact False.elim ((home_strict h).ne eq)
    · exact h
    · exact False.elim ((home_strict h).ne eq.symm)
  · intro eq
    rw [home, home, eq]

theorem home_lt_iff (f : Fin u → ℕ) (i j : Fin u) : home f i < home f j ↔ f i < f j := by
  refine ⟨fun h => ?_, home_strict⟩
  exact lt_of_not_ge (fun le => h.not_ge (below_mono f le))

theorem intervals_disjoint (ne : f i ≠ f j) :
    Disjoint (rg (home f i) (multiplicity f (f i))) (rg (home f j) (multiplicity f (f j))) := by
  apply apart_disjoint
  exact (lt_or_gt_of_ne ne).imp ordered_intervals ordered_intervals

end CVPRelease.Slots
