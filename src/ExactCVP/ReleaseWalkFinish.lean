import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseVerifyBlock
import ExactCVP.ReleaseWalkFinishBoundary

/-!
# Physical leaf move for a stopped walk cursor

* `code pc` places 41 instructions at a caller-selected address. The
  caller dispatches here on a non-ask phase. Execution returns live at
  `pc + length`, without consuming a tick of the continuation.
* `exact_run` and `runs` certify the named text. `placed` gives the exact
  machine move, `Return.clock` its bill, and `budget_eq` its uniform
  polynomial cap. These results need only a block fitting the height.
* `finish` specializes to a block of the given height and records the
  four output words, the physical frame and the deterministic return.
  `leaf` exposes the move alone. `local_leaf` instantiates the leaf field
  of `WalkState.Local` for a caller with a designated leaf entry and exit.
* `Boundary` exercises both failure paths and successful verification,
  followed immediately by a destructive caller instruction.
-/

namespace CVPRelease.WalkFinish

open WalkState CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory Program run)
open LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N P base dst h r pc : ℕ} {x : Block N} {s : State} {z : Machine} {H : Program}

/-- Exhaustive accounting at a stopped cursor. The last equality check
can reject a supplied natural even after a completed descent. -/
theorem paths (hN : 0 < N) (x : Block N) (valid : s.Valid h) (stop : s.phase ≠ .ask) :
    let out := verify hN x s.candidate
    let k := ticks s.candidate out
    (s.phase = .abort ∧ s.best = none ∧ out = none ∧ k = 13) ∨
    (s.phase = .finish ∧ ∃ v, s.best = some v ∧
      ((value x 0 (decode hN v) = v ∧ out = some (decode hN v) ∧ k = 33) ∨
       (value x 0 (decode hN v) ≠ v ∧ out = none ∧ k = 38))) := by
  dsimp only
  cases e : s.phase with
  | ask => contradiction
  | abort =>
    rw [State.candidate, e]
    exact .inl ⟨rfl, valid.abort e, rfl, rfl⟩
  | finish =>
    obtain ⟨v, saved⟩ := Option.ne_none_iff_exists'.mp (valid.finish e).2
    refine .inr ⟨rfl, v, saved, ?_⟩
    rw [State.candidate, e, ite_eq_left rfl, saved]
    by_cases good : value x 0 (decode hN v) = v
    · have out : verify hN x (some v) = some (decode hN v) := by simp [verify, good]
      rw [out]
      exact .inl ⟨good, rfl, rfl⟩
    · have out : verify hN x (some v) = none := by simp [verify, good]
      rw [out]
      exact .inr ⟨good, rfl, rfl⟩

/-- The caller can reserve a single fuel allowance and a larger footprint
before the cursor or its candidate is known. The postcondition refers
only to the incoming memory and the returned memory. -/
theorem uniform_runs {m : Memory} {E : Finset ℕ} (allow : writes ⊆ E)
    (hN : 0 < N) (fit : N ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x)
    (a : s.At h P m) (valid : s.Valid h) (stop : s.phase ≠ .ask) :
    Runs (window h base P) text m 38 E (selected m).At :=
  (runs hN fit high hx fixed enc a valid stop).mono allow (ticks_le ..) (fun _ _ post => post.1)

/-- The returning leaf at any live PC. The cost and the write certificate
apply to the same execution that implements the original word reader. -/
theorem finish (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (high : 256 < base)
    (height_eq : height x = h)
    (fixed : Fixed z.mem N P base dst h r) (enc : BlockABI.Encoded z.mem base x)
    (a : s.At h P z.mem) (valid : s.Valid h) (stop : s.phase ≠ .ask)
    (live : z.halted = false) (here : At H z.pc (code z.pc)) :
    let out := verify hN x s.candidate
    let k := ticks s.candidate out
    Runs (window h base P) text z.mem k writes (selected z.mem).At ∧
    ∃ t, Return H h base P z t k ∧
      Adaptive.Move H writes (budget h base P z.pc) z t ⟨k, t.time - z.time⟩ ∧
      t.pc = z.pc + (code z.pc).length ∧ t.halted = false ∧ run H k z = PMF.pure t ∧
      (selected z.mem).At t.mem ∧ BlockABI.Result t.mem out ∧ BlockABI.observe N t.mem = out ∧
      (out = none → t.mem 250 = 0 ∧ t.mem 251 = 0 ∧ t.mem 252 = 0 ∧ t.mem 253 = 0) ∧
      t.time ≤ z.time + (budget h base P z.pc).time ∧ PrefixIn text z.mem k writes ∧
      SameOutside writes z.mem t.mem ∧ Fixed t.mem N P base dst h r ∧
      BlockABI.Encoded t.mem base x ∧
      (∀ j ≤ k, ∀ u ∈ (run H j z).support,
        SameOutside writes z.mem u.mem ∧ Fixed u.mem N P base dst h r ∧
          BlockABI.Encoded u.mem base x) ∧
      ∀ n, run H (k+n) z = run H n t := by
  intro out k
  have hx : Fits x h := height_eq ▸ height_spec x
  have cert := runs hN fit high hx fixed enc a valid stop
  obtain ⟨t, ret⟩ := placed hN fit hp high hx fixed enc a valid stop live here
  obtain ⟨_, result, read⟩ := ret.result hN fixed enc a
  refine ⟨cert.result (fun _ _ post => post.1), t, ret, ret.move, ?_, ret.live, ret.run_eq,
    ret.words, result, read, ?_, ret.time_le, ret.written, ret.frame, keep_fixed fixed ret.frame,
    keep_encoded high enc ret.frame, ?_, ret.resume⟩
  · rw [code_length]
    exact ret.next
  · intro failure
    apply ret.failure
    rw [selected_eq hN a fixed enc, show verify hN x s.candidate = none from failure]
    rfl
  · intro j hj u hu
    have fr := ret.frame_at hj hu
    exact ⟨fr, keep_fixed fixed fr, keep_encoded high enc fr⟩

/-- The physical obligation before widening to a host's write set and
budget. Placement and the entry PC may be supplied separately. -/
theorem leaf (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed z.mem N P base dst h r) (enc : BlockABI.Encoded z.mem base x)
    (a : s.At h P z.mem) (valid : s.Valid h) (stop : s.phase ≠ .ask)
    (live : z.halted = false) (entry : z.pc = pc) (here : At H pc (code pc)) :
    ∃ t d, Adaptive.Move H writes (budget h base P pc) z t d ∧
      t.pc = pc + length ∧ t.halted = false ∧ (selected z.mem).At t.mem ∧
      PrefixIn text z.mem d.ticks writes ∧ SameOutside writes z.mem t.mem ∧
      Fixed t.mem N P base dst h r ∧ BlockABI.Encoded t.mem base x := by
  subst pc
  obtain ⟨t, ret⟩ := placed hN fit hp high hx fixed enc a valid stop live here
  exact ⟨t, _, ret.move, ret.next, ret.live, ret.words, ret.written, ret.frame,
    keep_fixed fixed ret.frame, keep_encoded high enc ret.frame⟩

/-- Supply exactly the leaf field of the existing local interface. The
outer dispatch establishes the entry PC. The caller chooses the allowance
and declares the live continuation to be a return site. -/
theorem local_leaf {L : Site} (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P)
    (high : 256 < L.base) (hx : Fits x h)
    (here : At L.program pc (code pc))
    (entry : ∀ r s z, L.atNode r s z → s.phase ≠ .ask → z.pc = pc)
    (exit : ∀ t : Machine, t.pc = pc + length → t.halted = false → L.atReturn t)
    (allow : writes ⊆ L.writes) (cost : (budget h L.base P pc).fits L.budget.leaf) :
    ∀ r s z, Here L x P h r s z → s.phase ≠ .ask →
      ∃ t d, Adaptive.Move L.program L.writes L.budget.leaf z t d ∧
        L.atReturn t ∧ (selected z.mem).At t.mem := by
  intro r s z node stop
  have eq := entry r s z node.site stop
  subst pc
  obtain ⟨t, ret⟩ := placed hN fit hp high hx node.params node.encoded node.cursor
    node.valid stop node.live here
  exact ⟨t, _, ret.move_into allow cost, exit t ret.next ret.live, ret.words⟩

#print axioms text
#print axioms code
#print axioms length
#print axioms writeList
#print axioms ticks
#print axioms window
#print axioms budget
#print axioms clean
#print axioms code_eq
#print axioms code_length
#print axioms writes_subset
#print axioms candidate_bits
#print axioms supply
#print axioms sanitize_operands
#print axioms sanitize_path
#print axioms exact_run
#print axioms runs
#print axioms address_bound
#print axioms budget_eq
#print axioms price_le
#print axioms placed
#print axioms embedded
#print axioms Return.protected_at
#print axioms Return.clock
#print axioms Return.abort_clock
#print axioms paths
#print axioms uniform_runs
#print axioms finish
#print axioms leaf
#print axioms local_leaf
#print axioms Boundary.program
#print axioms Boundary.singleton_cases
#print axioms Boundary.skew_cases
#print axioms Boundary.giant_failures

end CVPRelease.WalkFinish
