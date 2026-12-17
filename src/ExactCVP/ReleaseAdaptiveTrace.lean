import ExactCVP.ReleaseAdaptivePath

/-!
# Physical histories of an adaptive tree

A turn retains the actual states on both sides of the placed majority
loop. Its visits, prices and register bit all refer to that same return.
The list is a mathematical observation and occupies no host memory.
-/

namespace CVPRelease.Adaptive

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVPRelease.Flow

variable {P k : ℕ} {α : Type} {M : Host P α} {Z : Program} {T : ℕ → ℕ}
  {s : State} {tree : Walk.Tree P α}

structure Turn (P : ℕ) where
  query : Walk.Query P
  bank : ℕ
  ptr : ℕ
  input : State
  reply : Exit Bool
  visits : List Repeat.Visit
  next : State
  enter : Charge
  leave : Charge

def Turn.bit (v : Turn P) := Verdict.registerBit v.reply
def Turn.answer (v : Turn P) := (v.query, v.bit)
def Turn.ticks (v : Turn P) := v.enter.ticks + v.reply.ticks + v.leave.ticks
def Turn.time (v : Turn P) :=
  v.enter.time + (v.reply.state.time - v.input.time) + v.leave.time

/-- An annotated leaf. The final connector is charged exactly once. -/
structure Record (P : ℕ) (α : Type) where
  turns : List (Turn P)
  result : α
  leaf : Charge

def Turn.cons (v : Turn P) (r : Record P α) : Record P α :=
  {r with turns := v :: r.turns}

def Turn.prepend (v : Turn P) (z : Exit (Record P α)) : Exit (Record P α) :=
  ⟨v.cons z.value, z.state, v.enter.ticks + (v.reply.ticks + (v.leave.ticks + z.ticks))⟩

/-- The support and error statements here are consequences of executing
the guest. No field asks for the supported answer to be the truth bit. -/
structure Turn.Valid (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ)
    (s : State) (v : Turn P) : Prop where
  legal : Walk.Valid v.query
  entry : Entry M Z T k v.query s v.input v.bank v.ptr v.enter
  supported : ∃ b μ, (b = true ↔ Walk.Yes v.query) ∧
    Repeat.Boosted M.program Z v.bank v.ptr k v.input (Signed.wire v.query) (T P) b μ ∧
    v.reply ∈ μ.support
  returned : Repeat.End Z v.bank v.ptr (Vote.repetitions k) (T P)
    v.input (Signed.wire v.query) v.reply
  history : Repeat.History M.program Z v.bank v.ptr (Vote.repetitions k)
    v.input (Signed.wire v.query) (T P) ⟨v.visits, v.reply.state, v.reply.ticks⟩
  count : Repeat.readCount v.reply = Vote.tally (Repeat.replies v.visits)
  move : Move M.program M.writes M.budget.leave v.reply.state v.next v.leave

variable {v : Turn P} {z : Exit (Record P α)}

theorem Turn.Valid.observed (h : v.Valid M Z T k s) : v.bit = v.reply.value := by
  rw [Turn.bit, Verdict.registerBit, h.returned.bit]
  cases v.reply.value <;> rfl

theorem Turn.Valid.oracle (h : v.Valid M Z T k s) :
    v.bit ∈ (Signed.oracle Z T P k v.query).support := by
  obtain ⟨_, _, _, call, hy⟩ := h.supported
  rw [Signed.oracle, ← call.law]
  exact (PMF.mem_support_map_iff ..).mpr ⟨_, hy, rfl⟩

theorem Turn.Valid.vote (h : v.Valid M Z T k s) :
    v.visits.length = Vote.repetitions k ∧
    v.bit = Vote.majority (Vote.repetitions k) (Vote.tally (Repeat.replies v.visits)) :=
  ⟨h.history.length, h.observed.trans (h.returned.majority.trans (congrArg _ h.count))⟩

theorem Turn.Valid.bill (h : v.Valid M Z T k s) :
    v.reply.state.time = v.input.time +
        Repeat.bill v.input.pc Z.length v.ptr (Vote.repetitions k) v.visits ∧
    v.reply.ticks = Repeat.tickBill (Vote.repetitions k) v.visits :=
  h.history.exact

theorem Turn.Valid.clock (h : v.Valid M Z T k s) : v.next.time = s.time + v.time := by
  have pre := h.entry.move.path.time
  have post := h.move.path.time
  have guest := h.bill.1
  unfold Turn.time
  omega

theorem Turn.Valid.bounds (h : v.Valid M Z T k s) :
    v.ticks ≤ M.budget.nodeTicks ∧ v.time ≤ M.budget.nodeTime := by
  have pre := h.entry.move.bound
  have post := h.move.bound
  have ticks := h.returned.ticks.trans h.entry.limit.1
  have time := (Nat.sub_le_iff_le_add'.mpr h.returned.timeBound).trans h.entry.limit.2
  exact ⟨Nat.add_le_add (Nat.add_le_add pre.1 ticks) post.1,
    Nat.add_le_add (Nat.add_le_add pre.2 time) post.2⟩

theorem Turn.Valid.frame (h : v.Valid M Z T k s) : SameOutside M.frame s.mem v.next.mem :=
  (h.entry.move.frame.union_trans h.returned.same).trans
    (h.move.frame.mono Finset.subset_union_left)

/-- Physical support for a whole turn, with no padding at either connector. -/
theorem Turn.Valid.physical (h : v.Valid M Z T k s) :
    v.next ∈ (run M.program v.ticks s).support := by
  obtain ⟨_, _, _, call, hy⟩ := h.supported
  rw [Turn.ticks, run_add, run_add, h.entry.move.path.run_eq, PMF.pure_bind]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨_, call.run.physical.physical _ hy,
    by rw [h.move.path.run_eq, PMF.mem_support_pure_iff]⟩

/-- The next tree is indexed by the physical register. The next physical
entry is exactly the state reached by the previous return connector. -/
inductive Path (M : Host P α) (Z : Program) (T : ℕ → ℕ) (k : ℕ) :
    Walk.Tree P α → State → Exit (Record P α) → Prop where
  | leaf {a : α} {s t : State} {d : Charge}
      (ready : Ready M (.leaf a) s) (move : Move M.program M.writes M.budget.leaf s t d)
      (out : Done M a t) :
      Path M Z T k (.leaf a) s ⟨⟨[], a, d⟩, t, d.ticks⟩
  | call {f : Bool → Walk.Tree P α} {s : State} {v : Turn P} {z : Exit (Record P α)}
      (ready : Ready M (.call v.query f) s) (one : v.Valid M Z T k s)
      (tail : Path M Z T k (f v.bit) v.next z) :
      Path M Z T k (.call v.query f) s (v.prepend z)

namespace Path

theorem ready (h : Path M Z T k tree s z) : Ready M tree s := by
  cases h with
  | leaf r _ _ => exact r
  | call r _ _ => exact r

theorem done (h : Path M Z T k tree s z) : Done M z.value.result z.state := by
  induction h with
  | leaf _ _ out => exact out
  | call _ _ _ ih => exact ih

theorem trace (h : Path M Z T k tree s z) :
    tree.Trace (z.value.turns.map Turn.answer) z.value.result := by
  induction h with
  | leaf => exact .leaf _
  | call _ _ _ ih => exact .call ih

theorem length (h : Path M Z T k tree s z) : z.value.turns.length ≤ tree.depth := by
  simpa only [List.length_map] using h.trace.length_le

theorem each (h : Path M Z T k tree s z) :
    ∀ v ∈ z.value.turns, ∃ a, v.Valid M Z T k a := by
  induction h with
  | leaf => exact fun _ hy => False.elim (List.not_mem_nil hy)
  | call _ one _ ih => exact List.forall_mem_cons.mpr ⟨⟨_, one⟩, ih⟩

theorem frame (h : Path M Z T k tree s z) : SameOutside M.frame s.mem z.state.mem := by
  induction h with
  | leaf _ move _ => exact move.frame.mono Finset.subset_union_left
  | call _ one _ ih => exact one.frame.trans ih

theorem exact (h : Path M Z T k tree s z) :
    z.ticks = (z.value.turns.map Turn.ticks).sum + z.value.leaf.ticks ∧
    z.state.time = s.time + (z.value.turns.map Turn.time).sum + z.value.leaf.time := by
  induction h with
  | leaf _ move _ => simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero,
      move.path.time, and_self]
  | call _ one _ ih =>
    simp only [Turn.prepend, Turn.cons, List.map_cons, List.sum_cons,
      ih.1, ih.2, one.clock, Turn.ticks, Nat.add_assoc, and_self]

/-- A sharper charge for an early abort or a short branch. -/
theorem bounds (h : Path M Z T k tree s z) :
    z.ticks ≤ M.budget.ticks z.value.turns.length ∧
    z.state.time ≤ s.time + M.budget.time z.value.turns.length := by
  induction h with
  | leaf _ move _ =>
    simp only [Budget.ticks, Budget.time, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact ⟨move.bound.1, move.path.time.le.trans (Nat.add_le_add_left move.bound.2 _)⟩
  | call _ one _ ih =>
    have ticks := one.bounds.1
    have time := one.bounds.2
    have clock := one.clock
    simp only [Turn.prepend, Turn.cons, List.length_cons, Budget.ticks, Budget.time,
      Nat.succ_mul, Turn.ticks] at ih ticks ⊢
    omega

theorem depth_bounds (h : Path M Z T k tree s z) {n : ℕ} (le : tree.depth ≤ n) :
    z.ticks ≤ M.budget.ticks n ∧ z.state.time ≤ s.time + M.budget.time n := by
  have len := h.length.trans le
  exact ⟨h.bounds.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _),
    h.bounds.2.trans (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ len) _) _)⟩

/-- In particular, the residual path returned by a cut is executable
from its own entry, even when the prefix used a random number of ticks. -/
theorem physical (h : Path M Z T k tree s z) :
    z.state ∈ (run M.program z.ticks s).support := by
  induction h with
  | leaf _ move _ =>
    rw [move.path.run_eq, PMF.mem_support_pure_iff]
  | @call _ a v w _ one _ ih =>
    have split : (v.prepend w).ticks = v.ticks + w.ticks := by
      simp only [Turn.prepend, Turn.ticks, Nat.add_assoc]
    rw [split, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨v.next, one.physical, ih⟩

/-- Cut the run after any number of completed calls. The suffix starts
in the actual, still live state with the corresponding residual ticks. -/
theorem cut (h : Path M Z T k tree s z) {i : ℕ} (hi : i ≤ z.value.turns.length) :
    ∃ sub t w, Path M Z T k sub t w ∧ w.value.turns = z.value.turns.drop i ∧
      w.value.result = z.value.result ∧ w.state = z.state ∧
      z.ticks = ((z.value.turns.take i).map Turn.ticks).sum + w.ticks ∧
      t ∈ (run M.program ((z.value.turns.take i).map Turn.ticks).sum s).support ∧
      t.time = s.time + ((z.value.turns.take i).map Turn.time).sum ∧
      SameOutside M.frame s.mem t.mem := by
  induction i generalizing tree s z with
  | zero =>
    exact ⟨tree, s, z, h, rfl, rfl, rfl, (Nat.zero_add _).symm,
      (PMF.mem_support_pure_iff ..).mpr rfl, rfl, SameOutside.refl _ _⟩
  | succ i ih =>
    cases h with
    | leaf => exact False.elim (Nat.not_succ_le_zero _ hi)
    | @call f a v y _ one tail =>
      obtain ⟨sub, t, w, path, turns, res, state, ticks, reached, time, same⟩ :=
        ih tail (Nat.le_of_succ_le_succ hi)
      simp only [Turn.prepend, Turn.cons, List.take_succ_cons, List.drop_succ_cons,
        List.map_cons, List.sum_cons]
      refine ⟨sub, t, w, path, turns, res, state, ?_, ?_, ?_, one.frame.trans same⟩
      · simp only [ticks, Turn.ticks, Nat.add_assoc]
      · rw [run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨v.next, one.physical, reached⟩
      · rw [time, one.clock, Nat.add_assoc]

end Path

#print axioms Turn.Valid.physical
#print axioms Path.exact
#print axioms Path.bounds
#print axioms Path.physical
#print axioms Path.cut

end CVPRelease.Adaptive
