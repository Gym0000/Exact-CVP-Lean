import ExactCVP.ReleaseWalkProgram
import ExactCVP.ReleaseWalkProbability

/-!
# Physical transcripts

Every completed level makes the same ordered list of 28 calls for its
incoming state. Only the analysis uses the list of states given by the
true minima. It is independent of the multiplier.
-/

namespace CVPRelease.Walk

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {P N : ℕ} {α β : Type} {xs : List (Query P × Bool)}

namespace Tree

/-- Split a trace exactly at a sequencing boundary. -/
theorem Trace.chain_inv {t : Tree P α} {k : α → Tree P β} {out : β}
    (tr : (t.chain k).Trace xs out) :
    ∃ ys zs a, xs = ys ++ zs ∧ t.Trace ys a ∧ (k a).Trace zs out := by
  induction t generalizing xs with
  | leaf a => exact ⟨[],xs,a,rfl,.leaf a,tr⟩
  | call q f ih =>
    rw [chain] at tr
    cases tr with
    | call tail =>
      obtain ⟨ys,zs,a,rfl,front,back⟩ := ih _ tail
      exact ⟨_ :: ys,zs,a,rfl,.call front,back⟩

theorem Trace.result_eq_replay {t : Tree P α} {a : α} (tr : t.Trace xs a)
    (answer : Query P → Bool) (bits : ∀ qb ∈ xs, qb.2 = answer qb.1) :
    a = t.replay answer := by
  induction tr with
  | leaf => rfl
  | @call q f b xs a _ ih =>
    have eq : b = answer q := bits (q,b) List.mem_cons_self
    rw [replay, ← eq]
    exact ih fun qb h => bits qb (List.mem_cons_of_mem _ h)

end Tree

/-- The numerical minimum is taken over all positive batches, including
when more than one is positive. Abort occurs exactly for an empty set. -/
theorem select_spec (m : ℕ) (a b c d : Bool) :
    let wins := fun v => (v = 2*m ∧ a = true) ∨ (v = 2*m+1 ∧ b = true) ∨
      (v = 2*m+2 ∧ c = true) ∨ (v = 2*m+3 ∧ d = true)
    match select m a b c d with
    | none => ∀ v, ¬wins v
    | some v => wins v ∧ ∀ u, wins u → v ≤ u := by
  dsimp only [select]
  split_ifs <;> simp_all <;> omega

theorem scan_trace {q : ℤ → Query P} {rhs : List ℤ} {seen out : Bool}
    (tr : (scan q rhs seen).Trace xs out) :
    xs.map Prod.fst = rhs.map q ∧ out = (seen || xs.any Prod.snd) := by
  induction rhs generalizing seen xs with
  | nil =>
    rw [scan] at tr
    cases tr
    simp
  | cons a rest ih =>
    rw [scan] at tr
    cases tr with
    | call tail =>
      obtain ⟨calls, result⟩ := ih tail
      rw [List.map_cons, List.map_cons, calls, List.any_cons, result, Bool.or_assoc]
      exact ⟨rfl,rfl⟩

/-- The actual query order at one level, as a function of the incoming state. -/
def levelQueries (hN : 0 < N) (x : Block N) (P D r l m : ℕ) : List (Query P) :=
  let batch := fun v => (targets (blocks P)).map (input hN x P D r l v)
  batch (2*m) ++ (batch (2*m+1) ++ (batch (2*m+2) ++ batch (2*m+3)))

theorem level_length (hN : 0 < N) (x : Block N) (P D r l m : ℕ) :
    (levelQueries hN x P D r l m).length = 28 := by
  simp only [levelQueries, List.length_append, List.length_map]
  rfl

/-- Partition an arbitrary transcript into the four actual batches.
Their ORs determine the state passed down to the next level. -/
theorem level_batches {hN : 0 < N} {x : Block N} {D r l m : ℕ} {out : Option ℕ}
    (tr : (four (target hN x P D r l) m).Trace xs out) :
    let batch := fun v => (targets (blocks P)).map (input hN x P D r l v)
    ∃ a b c d : List (Query P × Bool), xs = a ++ (b ++ (c ++ d)) ∧
      a.map Prod.fst = batch (2*m) ∧ b.map Prod.fst = batch (2*m+1) ∧
      c.map Prod.fst = batch (2*m+2) ∧ d.map Prod.fst = batch (2*m+3) ∧
      out = select m (a.any Prod.snd) (b.any Prod.snd) (c.any Prod.snd) (d.any Prod.snd) := by
  intro batch
  unfold four target at tr
  obtain ⟨a,_,_,rfl,ta,tr⟩ := tr.chain_inv
  obtain ⟨b,_,_,rfl,tb,tr⟩ := tr.chain_inv
  obtain ⟨c,_,_,rfl,tc,tr⟩ := tr.chain_inv
  obtain ⟨d,_,_,rfl,td,tr⟩ := tr.chain_inv
  cases tr
  refine ⟨a,b,c,d,by rw [List.append_nil], (scan_trace ta).1, (scan_trace tb).1,
    (scan_trace tc).1, (scan_trace td).1, ?_⟩
  rw [(scan_trace ta).2, (scan_trace tb).2, (scan_trace tc).2, (scan_trace td).2]
  simp

/-- Even inconsistent repeated answers do not change the calls within a level. -/
theorem level_trace {hN : 0 < N} {x : Block N} {D r l m : ℕ} {out : Option ℕ}
    (tr : (four (target hN x P D r l) m).Trace xs out) :
    xs.map Prod.fst = levelQueries hN x P D r l m := by
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd,_⟩ := level_batches tr
  rw [List.map_append, List.map_append, List.map_append, ha, hb, hc, hd]
  rfl

/-- The expected query sequence on the true high-to-low path. -/
def pathQueries (hN : 0 < N) (x : Block N) (P D r : ℕ) : ℕ → List (Query P)
  | 0 => []
  | l+1 => levelQueries hN x P D r l (minimum x (l+1)) ++ pathQueries hN x P D r l

theorem path_length (hN : 0 < N) (x : Block N) (P D r h : ℕ) :
    (pathQueries hN x P D r h).length = 28*h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pathQueries, List.length_append, level_length, ih, Nat.mul_succ, Nat.add_comm]

theorem descend_true_trace {hN : 0 < N} {x : Block N} {D r h : ℕ} {out : Option ℕ}
    (ok : OnPath x h (fun i v => (target hN x P D r i v).replay truth))
    {l : ℕ} (hl : l ≤ h)
    (tr : (descend (target hN x P D r) l (minimum x l)).Trace xs out)
    (bits : ∀ qb ∈ xs, qb.2 = truth qb.1) :
    xs.map Prod.fst = pathQueries hN x P D r l := by
  induction l generalizing xs with
  | zero =>
    rw [descend] at tr
    cases tr
    rfl
  | succ l ih =>
    rw [descend] at tr
    obtain ⟨ys,zs,a,rfl,front,tail⟩ := tr.chain_inv
    have eq := front.result_eq_replay truth fun qb hq => bits qb (List.mem_append_left _ hq)
    rw [four_replay, firstFour_correct hN ok hl] at eq
    subst a
    rw [List.map_append, pathQueries, level_trace front]
    exact congrArg (_ ++ ·) (ih (by omega) tail fun qb hq => bits qb (List.mem_append_right _ hq))

end CVPRelease.Walk
