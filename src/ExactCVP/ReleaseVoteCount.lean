import ExactCVP.ReleaseVoteObserve

/-!
# Strict majority by a single natural number counter

`counts` samples one fresh bit at a time and retains only the number of true
bits. The separate `draws` distribution records a list for reasoning about
paths. Its pushforward gives exactly the counter law.
-/

namespace CVPRelease.Vote

open scoped ENNReal

/-- Counter update for one new answer. -/
def addVote (c : ℕ) (a : Bool) : ℕ := c + a.toNat

/-- Ties, including the empty vote, go to false. -/
def majority (L c : ℕ) : Bool := decide (L < 2 * c)

/-- Executable left-to-right count, initialized at zero. -/
def tally (xs : List Bool) : ℕ := xs.foldl addVote 0

/-- Deterministic result on a supplied sequence of answers. -/
def majorityList (xs : List Bool) : Bool := majority xs.length (tally xs)

/-- The number of errors in a vote of length `L` with `c` true answers.
This statistic is used in the analysis only. -/
def numberWrong (b : Bool) (L c : ℕ) : ℕ := if b then L - c else c

theorem foldl_addVote (xs : List Bool) (c : ℕ) :
    xs.foldl addVote c = c + xs.count true := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    cases a <;> simp [addVote, Nat.add_comm, Nat.add_left_comm]

theorem tally_eq_count (xs : List Bool) : tally xs = xs.count true := by
  rw [tally, foldl_addVote, zero_add]

theorem tally_cons (a : Bool) (xs : List Bool) :
    tally (a :: xs) = addVote (tally xs) a := by
  rw [tally_eq_count, List.count_cons, tally_eq_count]
  cases a <;> rfl

theorem tally_le_length (xs : List Bool) : tally xs ≤ xs.length := by
  rw [tally_eq_count]
  exact List.count_le_length

theorem tally_take (xs : List Bool) (i : ℕ) :
    tally (xs.take i) ≤ min i xs.length := by
  simpa only [List.length_take] using tally_le_length (xs.take i)

theorem numberWrong_addVote (b a : Bool) {c L : ℕ} (hc : c ≤ L) :
    numberWrong b (L + 1) (addVote c a) =
      numberWrong b L c + (if a = b then 0 else 1) := by
  cases b <;> cases a <;> simp [numberWrong, addVote]
  omega

theorem numberWrong_tally (b : Bool) (xs : List Bool) :
    numberWrong b xs.length (tally xs) = xs.count (!b) := by
  induction xs with
  | nil => simp [numberWrong, tally]
  | cons a xs ih =>
    rw [List.length_cons, tally_cons, numberWrong_addVote b a (tally_le_length xs), ih,
      List.count_cons]
    cases b <;> cases a <;> rfl

theorem majorityList_true_iff (xs : List Bool) :
    majorityList xs = true ↔ xs.count false < xs.count true := by
  have h := numberWrong_tally true xs
  have le := tally_le_length xs
  simp only [numberWrong, ↓reduceIte, Bool.not_true] at h
  simp only [majorityList, majority, decide_eq_true_eq, ← tally_eq_count]
  omega

theorem wrong_of_majority_ne {b : Bool} {L c : ℕ} (h : majority L c ≠ b) :
    (L + 1) / 2 ≤ numberWrong b L c := by
  cases b <;> simp [majority, numberWrong] at h ⊢ <;> omega

noncomputable section

/-- Each step samples the same law, independently of the current counter. -/
def counts (p : PMF Bool) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | L + 1 => (counts p L).bind fun c => p.map (addVote c)

/-- Output law of the counter implementation. -/
def voteLaw (p : PMF Bool) (L : ℕ) : PMF Bool := (counts p L).map (majority L)

theorem counts_le (p : PMF Bool) (L : ℕ) {c : ℕ} (hc : c ∈ (counts p L).support) :
    c ≤ L := by
  induction L generalizing c with
  | zero =>
    rw [counts, PMF.mem_support_pure_iff] at hc
    exact hc.le
  | succ L ih =>
    rw [counts, PMF.mem_support_bind_iff] at hc
    obtain ⟨d, hd, hc⟩ := hc
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    have := ih hd
    cases a <;> simp [addVote] <;> omega

variable {α : Type*}

/-- Independent full samples, used as a mathematical record of the trials. -/
def draws (q : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | L + 1 => q.bind fun a => (draws q L).map (a :: ·)

theorem mem_draws_iff (q : PMF α) (L : ℕ) (xs : List α) :
    xs ∈ (draws q L).support ↔ xs.length = L ∧ ∀ a ∈ xs, a ∈ q.support := by
  induction L generalizing xs with
  | zero => cases xs <;> simp [draws]
  | succ L ih =>
    rw [draws, PMF.mem_support_bind_iff]
    simp only [PMF.mem_support_map_iff, ih]
    constructor
    · rintro ⟨a, ha, ys, ⟨hlen, hall⟩, rfl⟩
      exact ⟨by simp [hlen], List.forall_mem_cons.mpr ⟨ha, hall⟩⟩
    · cases xs with
      | nil => simp
      | cons a ys =>
        rintro ⟨hlen, hall⟩
        obtain ⟨ha, hys⟩ := List.forall_mem_cons.mp hall
        exact ⟨a, ha, ys, ⟨Nat.succ.inj hlen, hys⟩, rfl⟩

/-- Point probabilities factor as the product of the individual masses.
This holds for arbitrary sample types, including the full RAM state. -/
theorem draws_mass (q : PMF α) (xs : List α) :
    draws q xs.length xs = (xs.map q).prod := by
  induction xs with
  | nil => exact PMF.pure_apply_self []
  | cons a xs ih =>
    rw [List.length_cons, draws, PMF.bind_apply, List.map_cons, List.prod_cons, ← ih]
    rw [tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single xs]
      · simp
      · intro ys hy
        exact ite_eq_right (fun he => hy (List.cons.inj he).2.symm)
    · intro b hb
      rw [PMF.map_apply]
      have hne : ∀ ys : List α, a :: xs ≠ b :: ys :=
        fun _ he => hb (List.cons.inj he).1.symm
      simp [hne]

/-- The ordering of the independent draws can be exchanged. This lets us
relate the counter loop to lists in their ordinary, forward order. -/
theorem counts_succ (p : PMF Bool) (L : ℕ) :
    counts p (L + 1) = p.bind fun a => (counts p L).map (fun c => addVote c a) := by
  rw [counts]
  exact PMF.bind_comm (counts p L) p (fun c a => PMF.pure (addVote c a))

/-- Reading the samples then folding gives exactly the counter distribution. -/
theorem counts_eq_draws (q : PMF α) (read : α → Bool) (L : ℕ) :
    counts (q.map read) L = (draws q L).map (fun xs => tally (xs.map read)) := by
  induction L with
  | zero => rw [counts, draws, PMF.pure_map]; rfl
  | succ L ih =>
    rw [counts_succ, PMF.bind_map, draws, PMF.map_bind, ih]
    congr 1
    funext a
    simp only [Function.comp_apply, PMF.map_comp, Function.comp_def, List.map_cons, tally_cons]

theorem voteLaw_eq_draws (q : PMF α) (read : α → Bool) (L : ℕ) :
    voteLaw (q.map read) L =
      (draws q L).map (fun xs => majorityList (xs.map read)) := by
  rw [voteLaw, counts_eq_draws, PMF.map_comp]
  ext b
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton
    ((draws q L).map (fun xs => majorityList (xs.map read)))]
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext xs
  by_cases hx : xs ∈ (draws q L).support
  · have len := ((mem_draws_iff q L xs).mp hx).1
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, majorityList,
      List.length_map, len]
  · simp [hx]

end

#print axioms addVote
#print axioms majority
#print axioms tally
#print axioms majorityList
#print axioms numberWrong
#print axioms voteLaw_eq_draws

end CVPRelease.Vote
