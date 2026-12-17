import ExactCVP.ReleaseAdaptiveNoisy

/-!
# A closed test of the adaptive call and both continuations

The all-zero side-two instance is legal and has a zero triangle. The
guest only needs to handle this query. Even after amplification, both a
verified bit and the abort branch really occur. The initial buffer begins
at the lowest permitted header address and the low scratch is dirty.
-/

namespace CVPRelease.Adaptive.Noisy

open LinftySVP.Algorithm Guest CVPRelease.Flow

def query : Walk.Query 2 := (fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)

theorem valid : Walk.Valid query :=
  ⟨le_rfl, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem yes : Walk.Yes query := ⟨0, 0, 0, rfl⟩

def program : Program := [.halt, .halt] ++ Consumer.code 2 guest ++ [.halt]

theorem placed : Placed program 2 (Consumer.code 2 guest) :=
  Consumer.placed_code [.halt, .halt] guest [.halt]

noncomputable section

variable (x : List Bool) (k : ℕ)

def wordAt (i : ℕ) : ℤ :=
  if 257 ≤ i then loadBits x (i - 257) else
  if i = 218 then Vote.repetitions k else
  if i = 219 then 257 else
  if i = 220 then (258 + x.length : ℕ) else -19

def memory : Memory :=
  Finsupp.onFinset (Finset.range (258 + x.length))
    (fun i => if i < 258 + x.length then wordAt x k i else 0)
    (by
      intro i hi
      by_contra hn
      exact hi (ite_eq_right (mt Finset.mem_range.mpr hn)))

def caller : State := {init (memory x k) with pc := 2}

theorem cell (i : ℕ) : (caller x k).mem i =
    if i < 258 + x.length then wordAt x k i else 0 := rfl

theorem start : Repeat.Start (258 + x.length) 257 (Vote.repetitions k) (caller x k) x := by
  refine ⟨rfl, init_wellFormed (memory x k), ?_, ?_, ?_, by decide, le_rfl, ?_, ?_, ?_⟩
  · rw [cell, ite_eq_left (by omega)]
    simp [wordAt]
  · rw [cell, ite_eq_left (by omega)]
    simp [wordAt]
  · rw [cell, ite_eq_left (by omega)]
    simp [wordAt]
  · rw [cell, ite_eq_left (by omega)]
    simp [wordAt]
  · intro i
    rw [cell, ite_eq_left (by omega), wordAt, ite_eq_left (by omega),
      show 257+1+i.val-257 = 1+i.val by omega, loadBits_bit]
    rfl
  · intro i hi
    rw [cell, ite_eq_right (by omega)]

theorem dirty : (caller x k).mem 215 = -19 ∧ (caller x k).mem 217 = -19 ∧
    (caller x k).mem 229 = -19 := by
  simp only [cell, wordAt]
  split_ifs <;> omega

/-- A constant sequence of either kind of reply has nonzero probability,
even at positive amplification precision. -/
theorem both_votes (b : Bool) : b ∈ (Vote.boosted guest x (budget x) k).support := by
  let t := result x (true,!b)
  have ht : t ∈ (execute guest x (budget x + 1)).support := by
    rw [law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_, coins_support true (!b), rfl⟩
  have bit : Vote.observe t.mem = b := by
    unfold t Vote.observe Vote.observeCells
    rw [(cells x true (!b)).1, (cells x true (!b)).2]
    cases b <;> decide
  rw [Vote.boosted, Vote.repeated_eq_paths]
  refine (PMF.mem_support_map_iff ..).mpr
    ⟨List.replicate (Vote.repetitions k) t, (Vote.mem_paths_iff ..).mpr ⟨List.length_replicate, ?_⟩, ?_⟩
  · intro u hu
    obtain rfl := (List.mem_replicate.mp hu).2
    exact ht
  · cases b <;> simp [Vote.pathVote, Vote.pathBits, List.map_replicate, bit, Vote.majorityList,
      Vote.majority, Vote.tally_eq_count, List.count_replicate, Vote.repetitions]

def rate (_ : ℕ) := budget (Signed.wire query)

def machine : Host 2 (Option Unit) :=
  Consumer.host program guest rate k (258 + (Signed.wire query).length) 257 2 query

def input (k : ℕ) := caller (Signed.wire query) k

/-- Exercise the same induction step with a proved local trial and two
leaf proofs. There is no triangle solver assumption in this example. -/
theorem run_example :
    ∃ μ, Run (machine k) guest rate k (Consumer.tree query) (input k) μ := by
  have sim : Connectors (machine k) guest rate k :=
    Consumer.connectors placed rate k _ _ query
  have ready : Ready (machine k) (Consumer.tree query) (input k) :=
    ⟨rfl, (start (Signed.wire query) k).well, Or.inl ⟨rfl, rfl, start _ _⟩⟩
  obtain ⟨_, recd⟩ := record_node sim valid ready (show true = true ↔ Walk.Yes query from
    ⟨fun _ => yes, fun _ => rfl⟩) (trial (Signed.wire query))
    (fun _ _ r => record_leaf sim r)
  exact ⟨_, recd.run ready.well⟩

/-- Both live outcomes occur in the same actual segment. The immediately
following instruction destroys either answer. -/
theorem both_branches :
    ∃ μ, Run (machine k) guest rate k (Consumer.tree query) (input k) μ ∧
      ∀ b : Bool, ∃ y ∈ μ.support, y.value = Consumer.value b ∧
        y.state.mem 215 = Verdict.word b ∧ y.state.halted = false ∧
        ∃ t : State, run program 1 y.state = PMF.pure t ∧ t.mem 215 = -1 := by
  obtain ⟨μ, h⟩ := run_example k
  refine ⟨μ, h, ?_⟩
  intro b
  have law := h.marginal.trans (Consumer.eval _ _)
  have hy : Consumer.value b ∈ (μ.map Exit.value).support := by
    rw [law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨b, both_votes (Signed.wire query) k b, rfl⟩
  obtain ⟨y, hy, out⟩ := (PMF.mem_support_map_iff ..).mp hy
  have ok := h.valid y hy
  refine ⟨y, hy, out, ?_, ok.live, (Consumer.clobber (Consumer.tail_placed placed)
    ok.rep.1 ok.live).2⟩
  exact ok.rep.2.trans ((congrArg Consumer.word out).trans (Consumer.word_value b))

end

#print axioms query
#print axioms program
#print axioms placed
#print axioms start
#print axioms dirty
#print axioms both_votes
#print axioms run_example
#print axioms both_branches

end CVPRelease.Adaptive.Noisy
