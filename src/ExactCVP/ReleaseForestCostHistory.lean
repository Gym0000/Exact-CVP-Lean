import ExactCVP.ReleaseForestCostSlot

/-!
# All histories of the original recursion

The outermost observation is at the head. Tape requests occur in reverse
list order, with each new block requested after its exact suffix is fixed.
The relation stores a concrete tape at each step by existential witness.
No feasibility or goodness test is performed on the computed rows.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging

variable {p n b f : ℕ} {C : Call p} {u : ℚ}

namespace Call

/-- Just the original polymorphic computation with its arguments bundled. -/
def eval {M : Type → Type} [Monad M] (C : Call p) (supply : RecPlan.SupplyBits M)
    (n b f : ℕ) : M (C.Output n) :=
  RecPlan.grow supply n b f C.basis C.target C.variance

theorem eval_stop {M : Type → Type} [Monad M] (supply : RecPlan.SupplyBits M)
    (move : (C.step n).variance = none) :
    C.eval supply n b (f+1) = pure [fun _ => 0] := by
  change (Projector.step C.basis C.variance n).variance = none at move
  rw [eval, RecPlan.grow, move]
  rfl

theorem eval_step {M : Type → Type} [Monad M] (supply : RecPlan.SupplyBits M)
    (move : (C.step n).variance = some u) :
    C.eval supply n b (f+1) =
      ((C.child n u).eval supply n b f >>= fun xs =>
        (C.child n u).result n b (C.scale n) xs <$> supply ((C.child n u).request n b xs)) := by
  change (Projector.step C.basis C.variance n).variance = some u at move
  rw [eval, RecPlan.grow, move]
  rfl

end Call

/-- Exact call-by-call accounting. The zero-fuel branch is retained to
allow arbitrary truncations in the correspondence theorems. -/
inductive History (n b : ℕ) : (f : ℕ) → (C : Call p) → C.Output n → List Slot → Prop
  | exhausted (C : Call p) : History n b 0 C [] []
  | stop {f : ℕ} {C : Call p} (move : (C.step n).variance = none) :
      History n b (f+1) C [fun _ => 0] []
  | emit {f : ℕ} {C : Call p} {u : ℚ} {xs : (C.child n u).Output n} {ss : List Slot}
      (move : (C.step n).variance = some u) (prev : History n b f (C.child n u) xs ss)
      (x : Front.Bits ((C.child n u).request n b xs)) :
      History n b (f+1) C ((C.child n u).result n b (C.scale n) xs x)
        ((C.child n u).slot n b (C.scale n) xs x :: ss)

variable {ys : C.Output n} {ss : List Slot}

/-- Every variable-length tape witness has positive support under the
actual fair supplier, even when it gives an empty table. -/
theorem History.support (h : History n b f C ys ss) :
    ys ∈ (C.eval RecPlan.fair n b f).support := by
  induction h with
  | exhausted => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | stop move =>
    rw [Call.eval_stop _ move]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  | emit move _ x ih =>
    rw [Call.eval_step _ move]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨_, ih,
      (PMF.mem_support_map_iff ..).mpr ⟨x, TableRows.uniform_mem x, rfl⟩⟩

theorem history_of_support (hy : ys ∈ (C.eval RecPlan.fair n b f).support) :
    ∃ ss, History n b f C ys ss := by
  induction f generalizing C with
  | zero =>
    have e : ys = [] := (PMF.mem_support_pure_iff ..).mp hy
    subst ys
    exact ⟨_, .exhausted _⟩
  | succ f ih =>
    cases move : (C.step n).variance with
    | none =>
      rw [Call.eval_stop _ move] at hy
      have e : ys = [fun _ => 0] := (PMF.mem_support_pure_iff ..).mp hy
      subst ys
      exact ⟨_, .stop move⟩
    | some u =>
      rw [Call.eval_step _ move] at hy
      obtain ⟨xs, hx, hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
      obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      obtain ⟨ss, hs⟩ := ih (C := C.child n u) hx
      exact ⟨_, .emit move hs x⟩

theorem support_iff :
    ys ∈ (C.eval RecPlan.fair n b f).support ↔ ∃ ss, History n b f C ys ss :=
  ⟨history_of_support, fun ⟨_, h⟩ => h.support⟩

/-- Output bound with no input hypotheses, including for truncated calls.
The singleton at rank zero fits even at zero padding and confidence. -/
theorem History.output (h : History n b f C ys ss) :
    ys.Nodup ∧ ys.length ≤ rows n b (C.out n) := by
  cases h with
  | exhausted => exact ⟨List.nodup_nil, Nat.zero_le _⟩
  | stop => exact ⟨List.nodup_singleton _, rows_pos ..⟩
  | @emit f D u xs _ _ _ x =>
    obtain ⟨nd, sub, bound⟩ := (C.child n u).result_spec n b (C.scale n) xs x
    exact ⟨nd, sub.length_le.trans bound⟩

theorem History.length_bits (h : History n b f C ys ss) :
    ys.length < 2 ^ indexCap n b (C.out n) ∧ ys.length.size ≤ indexCap n b (C.out n) := by
  have hlt := h.output.2.trans_lt (rows_lt ..)
  exact ⟨hlt, Nat.size_le.mpr hlt⟩

#print axioms RecPlan.emit
#print axioms RecPlan.grow
#print axioms RecPlan.build
#print axioms Call.eval
#print axioms Call.eval_step
#print axioms History.support
#print axioms history_of_support
#print axioms support_iff
#print axioms History.output
#print axioms History.length_bits
#print axioms History
#print axioms Call.eval_stop

end CVPRelease.ForestCost
