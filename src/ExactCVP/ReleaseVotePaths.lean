import ExactCVP.ReleaseVoteTail

/-!
# Repetition of the actual execution

`repeated` retains the counter. The auxiliary law `paths` records the full
terminal states for analysis. Its pushforward is exactly `repeated`, and
the bounds on time and peak refer to the recorded RAM calls themselves.
No RAM implementation of the outer loop is assumed.
-/

namespace CVPRelease.Vote

open LinftySVP.Algorithm
open scoped ENNReal

/-- Apply the two-cell observer to each supplied memory lookup function. -/
def pathBits {α : Type*} (mem : α → ℕ → ℤ) (xs : List α) : List Bool :=
  xs.map fun s => observe (mem s)

/-- Deterministic vote on a given path. -/
def pathVote {α : Type*} (mem : α → ℕ → ℤ) (xs : List α) : Bool :=
  majorityList (pathBits mem xs)

noncomputable section

/-- The decision law for any number of independent calls to `P` on `x`. -/
def repeated (P : Program) (x : List Bool) (T L : ℕ) : PMF Bool :=
  voteLaw (trialBit P x T) L

/-- The boosted decision kernel. No truth value is an argument to the kernel. -/
def boosted (P : Program) (x : List Bool) (T k : ℕ) : PMF Bool :=
  repeated P x T (repetitions k)

/-- Joint law of all terminal states of the independently initialized executions. -/
def paths (P : Program) (x : List Bool) (T L : ℕ) : PMF (List State) :=
  draws (execute P x (T + 1)) L

theorem counts_eq_paths (P : Program) (x : List Bool) (T L : ℕ) :
    counts (trialBit P x T) L =
      (paths P x T L).map (fun ss => tally (pathBits (fun s => s.mem) ss)) :=
  counts_eq_draws (execute P x (T + 1)) (fun s => observe s.mem) L

theorem repeated_eq_paths (P : Program) (x : List Bool) (T L : ℕ) :
    repeated P x T L = (paths P x T L).map (pathVote fun s => s.mem) :=
  voteLaw_eq_draws (execute P x (T + 1)) (fun s => observe s.mem) L

theorem error_eq_paths (P : Program) (x : List Bool) (T L : ℕ) (b : Bool) :
    error (repeated P x T L) b =
      (paths P x T L).toOuterMeasure {ss | pathVote (fun s => s.mem) ss ≠ b} := by
  rw [error_eq_event, repeated_eq_paths, PMF.toOuterMeasure_map_apply]
  rfl

theorem mem_paths_iff (P : Program) (x : List Bool) (T L : ℕ) (ss : List State) :
    ss ∈ (paths P x T L).support ↔
      ss.length = L ∧ ∀ s ∈ ss, s ∈ (execute P x (T + 1)).support :=
  mem_draws_iff _ _ _

/-- The actual call masses multiply, with no truncation of the state space. -/
theorem paths_product (P : Program) (x : List Bool) (T : ℕ) (ss : List State) :
    paths P x T ss.length ss = (ss.map (execute P x (T + 1))).prod :=
  draws_mass _ _

/-- Cost and counter bounds on an individual path, even if every reply is junk.
The time sum and maximum peak count only the underlying solver executions. -/
structure PathBounds (P : Program) (x : List Bool) (T L : ℕ) (ok : Memory → Prop)
    (ss : List State) : Prop where
  calls : ss.length = L
  each : ∀ s ∈ ss, s ∈ (execute P x (T + 1)).support ∧
    s.halted = true ∧ s.time ≤ T ∧ s.peak ≤ T ∧ ok s.mem
  totalTime : (ss.map (fun s => s.time)).sum ≤ L * T
  maxPeak : (ss.map (fun s => s.peak)).foldr max 0 ≤ T
  counter : tally (pathBits (fun s => s.mem) ss) ≤ L
  prefixCounter : ∀ i, tally (pathBits (fun s => s.mem) (ss.take i)) ≤ min i L

variable {P : Program} {x : List Bool} {T U L : ℕ} {ok correct : Memory → Prop}
  {b : Bool} {ss : List State}

private theorem path_costs (h : ∀ s ∈ ss, s.time ≤ T ∧ s.peak ≤ T) :
    (ss.map (fun s => s.time)).sum ≤ ss.length * T ∧
      (ss.map (fun s => s.peak)).foldr max 0 ≤ T := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨⟨ht, hp⟩, hall⟩ := List.forall_mem_cons.mp h
    obtain ⟨hts, hps⟩ := ih hall
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      List.foldr_cons]
    exact ⟨by omega, max_le hp hps⟩

theorem all_paths (h : Spec.Trial P x T ok correct) (hs : ss ∈ (paths P x T L).support) :
    PathBounds P x T L ok ss := by
  obtain ⟨len, each⟩ := (mem_paths_iff _ _ _ _ _).mp hs
  have bounds := fun s hs => h.1 s (each s hs)
  obtain ⟨ht, hp⟩ := path_costs (ss := ss) (T := T)
    (fun s hs => ⟨(bounds s hs).2.1, (bounds s hs).2.2.1⟩)
  rw [len] at ht
  refine ⟨len, fun s hs => ⟨each s hs, bounds s hs⟩, ht, hp, ?_, ?_⟩
  · exact (tally_le_length _).trans (by simp [pathBits, len])
  · intro i
    exact (tally_le_length _).trans (by simp [pathBits, len])

/-- The moment formula also holds for the literal count of wrong observations
on the full joint distribution of states. -/
theorem paths_mgf (P : Program) (x : List Bool) (T L : ℕ) (b : Bool) :
    mean (paths P x T L) (fun ss =>
      2 ^ (pathBits (fun s => s.mem) ss).count (!b)) = (1 + error (trialBit P x T) b) ^ L := by
  rw [← mgf_eq, counts_eq_paths, mean_map]
  apply mean_congr
  intro ss hs
  have len : (pathBits (fun s => s.mem) ss).length = L := by
    simpa only [pathBits, List.length_map] using ((mem_paths_iff _ _ _ _ _).mp hs).1
  rw [← numberWrong_tally b, len]

theorem paths_mgf_le (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) (L : ℕ) :
    mean (paths P x T L) (fun ss =>
      2 ^ (pathBits (fun s => s.mem) ss).count (!b)) ≤ ((4 : ℝ≥0∞) / 3) ^ L := by
  rw [paths_mgf, ← mgf_eq]
  exact mgf_le (trialBit_error h) L

/-- Intersecting with the resource bounds preserves the entire mass of
each answer. This includes the mass of the wrong answer. -/
theorem paths_mass (h : Spec.Trial P x T ok correct) (L : ℕ) (a : Bool) :
    (paths P x T L).toOuterMeasure
      {ss | PathBounds P x T L ok ss ∧ pathVote (fun s => s.mem) ss = a} =
        repeated P x T L a := by
  rw [repeated_eq_paths, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext ss
  exact ⟨fun hss => ⟨hss.1.2, hss.2⟩, fun hss => ⟨⟨all_paths h hss.2, hss.1⟩, hss.2⟩⟩

theorem repeated_tail (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) (L : ℕ) :
    error (repeated P x T L) b ≤ ((4 : ℝ≥0∞) / 3) ^ L / 2 ^ ((L + 1) / 2) :=
  voteLaw_tail (trialBit_error h) L

theorem boosted_error (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) (k : ℕ) :
    error (boosted P x T k) b ≤ 1 / 2 ^ k :=
  voteLaw_error (trialBit_error h) k

theorem boosted_success (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) (k : ℕ) :
    1 - 1 / 2 ^ k ≤ boosted P x T k b := by
  apply tsub_le_iff_right.mpr
  exact (success_add_error (boosted P x T k) b).symm.le.trans
    (add_le_add le_rfl (boosted_error h k))

theorem boosted_joint_success (h : Spec.Trial P x T ok (fun m => Spec.Stores m [b])) (k : ℕ) :
    1 - 1 / 2 ^ k ≤ (paths P x T (repetitions k)).toOuterMeasure
      {ss | PathBounds P x T (repetitions k) ok ss ∧ pathVote (fun s => s.mem) ss = b} := by
  rw [paths_mass h]
  exact boosted_success h k

theorem paths_later (h : Spec.Trial P x T ok correct) (le : T ≤ U) (L : ℕ) :
    paths P x U L = paths P x T L := by
  rw [paths, paths, execute_later h le]

theorem counts_later (h : Spec.Trial P x T ok correct) (le : T ≤ U) (L : ℕ) :
    counts (trialBit P x U) L = counts (trialBit P x T) L := by
  rw [trialBit_later h le]

theorem repeated_later (h : Spec.Trial P x T ok correct) (le : T ≤ U) (L : ℕ) :
    repeated P x U L = repeated P x T L := by
  rw [repeated, repeated, trialBit_later h le]

theorem boosted_later (h : Spec.Trial P x T ok correct) (le : T ≤ U) (k : ℕ) :
    boosted P x U k = boosted P x T k :=
  repeated_later h le _

/-- Additional fuel does not weaken the original cost guarantee. -/
theorem all_paths_later (h : Spec.Trial P x T ok correct) (le : T ≤ U)
    (hs : ss ∈ (paths P x U L).support) : PathBounds P x T L ok ss := by
  rw [paths_later h le] at hs
  exact all_paths h hs

end

#print axioms pathBits
#print axioms pathVote
#print axioms paths_product
#print axioms paths_mgf_le
#print axioms all_paths_later
#print axioms boosted_error
#print axioms boosted_joint_success

end CVPRelease.Vote
