import ExactCVP.ReleaseWalkCore

/-!
# The adaptive block search

Each level makes four batches of seven calls. All seven queries use the
same shifted edges and the same multiplier. After the level completes the
least successful target becomes the state for the next level.
-/

namespace CVPRelease.Walk

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVP.Checks.AVW

variable {N P : ℕ}

/-- Accumulate an OR without skipping a call after a positive reply. -/
def scan (q : ℤ → Query P) : List ℤ → Bool → Tree P Bool
  | [], seen => .leaf seen
  | rhs :: rest, seen => .call (q rhs) fun b => scan q rest (seen || b)

def target (hN : 0 < N) (x : Block N) (P D r l m : ℕ) : Tree P Bool :=
  scan (input hN x P D r l m) (targets (blocks P)) false

/-- Read the bits in increasing target order, with an explicit abort. -/
def select (m : ℕ) (a b c d : Bool) : Option ℕ :=
  if a then some (2*m) else
  if b then some (2*m+1) else
  if c then some (2*m+2) else
  if d then some (2*m+3) else none

def four (ask : ℕ → Tree P Bool) (m : ℕ) : Tree P (Option ℕ) :=
  (ask (2*m)).chain fun a =>
    (ask (2*m+1)).chain fun b =>
      (ask (2*m+2)).chain fun c =>
        (ask (2*m+3)).chain fun d =>
          .leaf (select m a b c d)

/-- Start with the current high-bit sum. A level with no successful
target halts immediately and does not make lower-level queries. -/
def descend (ask : ℕ → ℕ → Tree P Bool) : ℕ → ℕ → Tree P (Option ℕ)
  | 0, m => .leaf (some m)
  | l+1, m => (four (ask l) m).chain fun result =>
      match result with
      | none => .leaf none
      | some v => descend ask l v

/-- One fixed multiplier for the entire adaptive walk. -/
def block (hN : 0 < N) (x : Block N) (P h r : ℕ) : Tree P (Option ℕ) :=
  descend (target hN x P (Nat.pow 2 (h+3)) r) h 0

def checked (hN : 0 < N) (x : Block N) (P h r : ℕ) : Tree P (Option (Coord N)) :=
  (block hN x P h r).chain fun result => .leaf (verify hN x result)

/-! ## Replay and comparison to the high-bit algorithm -/

theorem scan_replay (answer : Query P → Bool) (q : ℤ → Query P) (xs : List ℤ) (seen : Bool) :
    (scan q xs seen).replay answer = (seen || xs.any fun rhs => answer (q rhs)) := by
  induction xs generalizing seen with
  | nil => simp [scan, Tree.replay]
  | cons rhs rest ih => rw [scan, Tree.replay, ih, List.any_cons, Bool.or_assoc]

theorem target_replay (answer : Query P → Bool) (hN : 0 < N) (x : Block N)
    (D r l m : ℕ) :
    (target hN x P D r l m).replay answer = true ↔
      ∃ rhs ∈ targets (blocks P), answer (input hN x P D r l m rhs) = true := by
  simp only [target, scan_replay, Bool.false_or, List.any_eq_true]

theorem four_replay (answer : Query P → Bool) (ask : ℕ → Tree P Bool) (m : ℕ) :
    (four ask m).replay answer = firstFour (fun v => (ask v).replay answer) m := by
  unfold four
  rw [Tree.replay_chain, Tree.replay_chain, Tree.replay_chain, Tree.replay_chain]
  rfl

theorem descend_replay (answer : Query P → Bool) (ask : ℕ → ℕ → Tree P Bool) (l m : ℕ) :
    (descend ask l m).replay answer =
      Minimum.walk (fun i v => (ask i v).replay answer) l m := by
  induction l generalizing m with
  | zero => rfl
  | succ l ih =>
    rw [descend, Tree.replay_chain, four_replay, Minimum.walk]
    cases firstFour (fun v => (ask l v).replay answer) m with
    | none => rfl
    | some v => exact ih v

/-! ## Legality of the full tree -/

theorem scan_legal (q : ℤ → Query P) (xs : List ℤ) (seen : Bool)
    (ok : ∀ rhs ∈ xs, Valid (q rhs)) : (scan q xs seen).Legal := by
  induction xs generalizing seen with
  | nil => trivial
  | cons rhs rest ih =>
    rw [scan, Tree.Legal]
    exact ⟨ok rhs List.mem_cons_self, fun _ => ih _ fun v hv => ok v (List.mem_cons_of_mem _ hv)⟩

theorem four_legal (ask : ℕ → Tree P Bool) (m : ℕ) (ok : ∀ v, (ask v).Legal) :
    (four ask m).Legal :=
  Tree.legal_chain (ok _) fun _ => Tree.legal_chain (ok _) fun _ =>
    Tree.legal_chain (ok _) fun _ => Tree.legal_chain (ok _) fun _ => True.intro

theorem descend_legal (ask : ℕ → ℕ → Tree P Bool) (l m : ℕ)
    (ok : ∀ i v, (ask i v).Legal) : (descend ask l m).Legal := by
  induction l generalizing m with
  | zero => trivial
  | succ l ih =>
    rw [descend]
    apply Tree.legal_chain (four_legal _ _ (ok l))
    rintro (_ | v)
    · trivial
    · exact ih v

theorem block_legal (hN : 0 < N) (x : Block N) (hp : 2 ≤ P) (h r : ℕ) :
    (block hN x P h r).Legal :=
  descend_legal _ _ _ fun l m =>
    scan_legal _ _ _ (fun _ hr => input_valid hN x hp (Nat.two_pow_pos _) r l m hr)

theorem checked_legal (hN : 0 < N) (x : Block N) (hp : 2 ≤ P) (h r : ℕ) :
    (checked hN x P h r).Legal :=
  Tree.legal_chain (block_legal hN x hp h r) fun _ => True.intro

/-! ## Query counts independent of truth, accuracy and hash quality -/

theorem scan_depth (q : ℤ → Query P) (xs : List ℤ) (seen : Bool) :
    (scan q xs seen).depth = xs.length := by
  induction xs generalizing seen with
  | nil => rfl
  | cons rhs rest ih => rw [scan, Tree.depth, ih, ih, max_self, List.length_cons]

theorem target_depth (hN : 0 < N) (x : Block N) (P D r l m : ℕ) :
    (target hN x P D r l m).depth = 7 :=
  scan_depth _ _ _

theorem four_depth (ask : ℕ → Tree P Bool) (m : ℕ) (size : ∀ v, (ask v).depth = 7) :
    (four ask m).depth ≤ 28 := by
  have step (v : ℕ) (k : Bool → Tree P (Option ℕ)) {n : ℕ} (hk : ∀ b, (k b).depth ≤ n) :
      ((ask v).chain k).depth ≤ 7 + n :=
    (Tree.depth_chain _ _ hk).trans_eq (by rw [size])
  exact step _ _ (n := 21) fun _ => step _ _ (n := 14) fun _ =>
    step _ _ (n := 7) fun _ => step _ _ (n := 0) fun _ => le_rfl

theorem descend_depth (ask : ℕ → ℕ → Tree P Bool) (l m : ℕ)
    (size : ∀ i v, (ask i v).depth = 7) : (descend ask l m).depth ≤ 28*l := by
  induction l generalizing m with
  | zero => exact le_rfl
  | succ l ih =>
    rw [descend, Nat.mul_succ, Nat.add_comm]
    refine (Tree.depth_chain _ _ (n := 28*l) ?_).trans (Nat.add_le_add_right
      (four_depth _ _ (size l)) _)
    rintro (_ | v)
    · exact Nat.zero_le _
    · exact ih v

theorem block_depth (hN : 0 < N) (x : Block N) (P h r : ℕ) :
    (block hN x P h r).depth ≤ 28*h :=
  descend_depth _ _ _ (target_depth hN x P _ r)

theorem checked_depth (hN : 0 < N) (x : Block N) (P h r : ℕ) :
    (checked hN x P h r).depth ≤ 28*h :=
  (Tree.depth_chain _ _ (n := 0) fun _ => le_rfl).trans (block_depth hN x P h r)

/-- Every transcript, including early aborts and arbitrary inconsistent
answers, costs at most 28 calls per available level. -/
theorem query_bound {hN : 0 < N} {x : Block N} {h r : ℕ}
    {xs : List (Query P × Bool)} {out : Option (Coord N)}
    (tr : (checked hN x P h r).Trace xs out) : xs.length ≤ 28*h :=
  tr.length_le.trans (checked_depth hN x P h r)

end CVPRelease.Walk
