import ExactCVP.ReleasePickScan

/-! # Streaming the exact left fold of Pick.search -/

namespace CVPRelease.PickLoop

private def prefer (a b : ℕ × ℕ) : ℕ × ℕ := if b.2 < a.2 then b else a

private theorem last_range (start len : ℕ) :
    List.range' start (len+1) = List.range' start len ++ [start+len] := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, ih]
    conv_rhs => rw [List.range'_succ]
    rw [List.cons_append, show start+1+len = start+(len+1) by omega]

theorem scores_succ (f : ℕ → ℕ) (k : ℕ) :
    Pick.scores f (k+1) = Pick.scores f k ++ [(k+1, f (k+1))] := by
  simp [Pick.scores, last_range, Nat.add_comm 1 k]

private theorem consistent (f : ℕ → ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (h : p.2 = f p.1) (all : ∀ q ∈ ps, q.2 = f q.1) :
    (ps.foldl prefer p).2 = f (ps.foldl prefer p).1 := by
  induction ps generalizing p with
  | nil => exact h
  | cons q ps ih =>
    rw [List.foldl_cons]
    apply ih
    · unfold prefer
      split
      · exact all _ List.mem_cons_self
      · exact h
    · exact fun r hr => all r (List.mem_cons_of_mem _ hr)

theorem search_next (f : ℕ → ℕ) {k : ℕ} (pos : 0 < k) :
    Pick.search f (k+1) = if f (k+1) < f (Pick.search f k) then k+1 else Pick.search f k := by
  unfold Pick.search
  rw [scores_succ]
  cases e : Pick.scores f k with
  | nil =>
    have := Pick.scores_length f k
    rw [e, List.length_nil] at this
    omega
  | cons p ps =>
    have good (q : ℕ × ℕ) (mem : q ∈ p :: ps) : q.2 = f q.1 :=
      ((Pick.mem_scores_iff f k q).mp (e.symm ▸ mem)).2.2
    have eq := consistent f p ps (good _ List.mem_cons_self)
      (fun _ hm => good _ (List.mem_cons_of_mem _ hm))
    change ((ps ++ [(k+1, f (k+1))]).foldl prefer p).1 =
      if f (k+1) < f (ps.foldl prefer p).1 then k+1 else (ps.foldl prefer p).1
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← eq]
    generalize ps.foldl prefer p = best
    unfold prefer
    dsimp only
    split <;> rfl

/-- All earlier indices have strictly larger scores, even for arbitrary ties. -/
theorem search_first (f : ℕ → ℕ) {k : ℕ} (pos : 0 < k) :
    ∀ r, 1 ≤ r → r < Pick.search f k → f (Pick.search f k) < f r := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : 0 < k
    · rw [search_next f hk]
      split
      · rename_i better
        intro r hr lt
        exact better.trans_le ((Pick.search_spec f hk).2.2 r hr (by omega))
      · exact ih hk
    · obtain rfl : k = 0 := by omega
      have := (Pick.search_spec f pos).2.1
      intro r hr lt
      omega

variable {m : ℕ} (xs : Fin m → ℚ) (s : ℚ) (n : ℕ)

/-- Index after exactly k visits. This expression occurs only in specifications. -/
def winner (k : ℕ) : ℕ := Pick.search (Pick.gap xs s n) k

/-- One more than the largest possible score before the first visit. -/
def bestGap (k : ℕ) : ℕ := if k = 0 then m+1 else Pick.gap xs s n (winner xs s n k)

theorem gap_bound (i : ℕ) : Pick.gap xs s n i ≤ m :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (Fin.isLt _))

theorem best_bound (k : ℕ) : bestGap xs s n k ≤ m+1 := by
  unfold bestGap
  split
  · exact le_rfl
  · exact (gap_bound ..).trans (Nat.le_succ _)

theorem winner_succ (k : ℕ) :
    winner xs s n (k+1) = if Pick.gap xs s n (k+1) < bestGap xs s n k
      then k+1 else winner xs s n k := by
  cases k with
  | zero =>
    rw [bestGap, ite_eq_left rfl, ite_eq_left (Nat.lt_succ_of_le (gap_bound ..))]
    exact rfl
  | succ k =>
    rw [bestGap, ite_eq_right (Nat.succ_ne_zero k)]
    exact search_next _ (Nat.succ_pos k)

theorem chosen_first (hn : 0 < n) :
    ∀ r, 1 ≤ r → r < Pick.choose xs s n →
      Pick.gap xs s n (Pick.choose xs s n) < Pick.gap xs s n r :=
  search_first _ (Pick.count_pos hn)

#print axioms search_next
#print axioms winner_succ
#print axioms chosen_first

end CVPRelease.PickLoop
