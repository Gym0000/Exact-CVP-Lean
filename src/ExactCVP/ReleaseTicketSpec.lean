import ExactCVP.Base

/-! Ticket semantics for cumulative weights. Only the specification uses a minimum.
The machine will maintain bounds on this cut by reading individual array cells. -/

namespace CVPRelease.Ticket

variable {N : ℕ}

/-- A possible answer is a strictly larger cumulative value or the end marker. -/
def exceeds (p : Fin N → ℕ) (t k : ℕ) : Prop :=
  if h : k < N then t < p ⟨k, h⟩ else True

theorem exists_exceeds (p : Fin N → ℕ) (t : ℕ) : ∃ k, exceeds p t k :=
  ⟨N, by simp [exceeds]⟩

/-- First strict upper bound, with sentinel `N`. -/
noncomputable def index (p : Fin N → ℕ) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_exceeds p t)

variable {p : Fin N → ℕ} {t : ℕ}

theorem index_spec (p : Fin N → ℕ) (t : ℕ) : exceeds p t (index p t) := by
  classical
  exact Nat.find_spec (exists_exceeds p t)

theorem index_min {k : ℕ} (hk : exceeds p t k) : index p t ≤ k := by
  classical
  exact Nat.find_min' (exists_exceeds p t) hk

theorem index_le (p : Fin N → ℕ) (t : ℕ) : index p t ≤ N :=
  index_min (by simp [exceeds])

theorem index_le_iff (sorted : Monotone p) (i : Fin N) :
    index p t ≤ i.val ↔ t < p i := by
  constructor
  · intro h
    have hN := lt_of_le_of_lt h i.isLt
    have key := index_spec p t
    rw [exceeds, dite_eq_left hN] at key
    exact lt_of_lt_of_le key (sorted (show (⟨index p t, hN⟩ : Fin N) ≤ i from h))
  · intro h
    exact index_min (by simpa [exceeds, i.isLt] using h)

theorem index_gt_iff (sorted : Monotone p) (i : Fin N) :
    i.val < index p t ↔ p i ≤ t := by
  rw [← not_le, index_le_iff sorted, not_lt]

/-- The left endpoint is zero for the first record. -/
def before (p : Fin N → ℕ) (i : Fin N) : ℕ :=
  if h : 0 < i.val then p ⟨i.val - 1, by omega⟩ else 0

def mass (p : Fin N → ℕ) (i : Fin N) : ℕ := p i - before p i

theorem before_le (sorted : Monotone p) (i : Fin N) : before p i ≤ p i := by
  unfold before
  split
  · exact sorted (Fin.mk_le_mk.mpr (Nat.sub_le ..))
  · exact Nat.zero_le _

theorem occurrence (sorted : Monotone p) (i : Fin N) :
    index p t = i.val ↔ before p i ≤ t ∧ t < p i := by
  rw [← index_le_iff sorted]
  unfold before
  split
  next h =>
    have key := index_gt_iff (t := t) sorted ⟨i.val - 1, by omega⟩
    dsimp only at key
    omega
  next => omega

/-- The final cumulative weight bounds the valid ticket domain. -/
def total (p : Fin N → ℕ) (hne : 0 < N) : ℕ := p ⟨N-1, by omega⟩

theorem le_total (sorted : Monotone p) (hne : 0 < N) (i : Fin N) :
    p i ≤ total p hne :=
  sorted (show i ≤ (⟨N-1, by omega⟩ : Fin N) from (show i.val ≤ N-1 by omega))

theorem sentinel (sorted : Monotone p) (hne : 0 < N) :
    index p t = N ↔ total p hne ≤ t := by
  have key := index_gt_iff (t := t) sorted ⟨N-1, by omega⟩
  dsimp only at key
  have := index_le p t
  unfold total
  omega

theorem valid (sorted : Monotone p) (hne : 0 < N) :
    index p t < N ↔ t < total p hne := by
  have := sentinel (t := t) sorted hne
  have := index_le p t
  omega

/-- The fiber in the entire valid ticket population is exactly a half-open interval. -/
theorem tickets_eq (sorted : Monotone p) (hne : 0 < N) (i : Fin N) :
    (Finset.range (total p hne)).filter (fun x => index p x = i.val) =
      Finset.Ico (before p i) (p i) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, occurrence sorted, Finset.mem_Ico]
  have := le_total sorted hne i
  omega

theorem ticket_count (sorted : Monotone p) (hne : 0 < N) (i : Fin N) :
    ((Finset.range (total p hne)).filter (fun x => index p x = i.val)).card = mass p i := by
  rw [tickets_eq sorted hne, Nat.card_Ico, mass]

theorem zero_mass (sorted : Monotone p) (i : Fin N) :
    mass p i = 0 ↔ ∀ x, index p x ≠ i.val := by
  unfold mass
  constructor
  · intro h x hx
    have := (occurrence sorted i).mp hx
    omega
  · intro h
    by_contra hpos
    exact h (before p i) ((occurrence sorted i).mpr ⟨le_rfl, by omega⟩)

theorem plateau (sorted : Monotone p) (i : Fin N) :
    before p i = p i ↔ ∀ x, index p x ≠ i.val := by
  rw [← zero_mass sorted, mass]
  have := before_le sorted i
  omega

/-- The proof budget is independent of the ticket and of the values in the table. -/
def fuel (N : ℕ) : ℕ := Nat.log 2 N + 1

theorem lt_pow_fuel (N : ℕ) : N < 2 ^ fuel N :=
  Nat.lt_pow_succ_log_self (by decide) N

end CVPRelease.Ticket
