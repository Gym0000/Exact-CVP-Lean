import ExactCVP.ReleaseSamplingABI
import ExactCVP.ReleaseDraw
import ExactCVP.ReleaseRollStream

/-!
# One physical index and coin read for shifted sampling

* `rollText` is fixed, coin-free text. `roll_exact` and `roll_runs` give the
  exact clock and library interface on one resident block.
* `list_runs` and `suffix_runs` allow surplus data. `roll_placed` gives the
  concrete return in the caller's program and `Returned.continue_run` the
  restart law. `charge_le` bounds charged time.
* `release` packages the register outputs with the pointwise integer plan
  identity. The comparison is a specification of the consumer of 240/241.
* `chunk_runs`, `read_trace` and `ReadTrace.placed_prefix` allow repeated calls.
  `ReadTrace.plan_run_eq` identifies first acceptance on the observed pairs.

The tape can be arbitrary throughout. Positivity of the squared width is
only used for the identification with the integer sampler's dyadic plan.
-/

namespace CVPRelease.Roll

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI

variable {w : Window} {m : Memory} {q c : ℚ} {p src : ℕ}
  {x : Scalar.Tape (blockSize q c p)}

/-- The complete handoff to an attempt tester. The two width inequalities
are per operand. Only the block's exclusive end and the source separation
are needed for addressing. -/
theorem release (hq : 0 < q) (hdr : Header m q c p) (base : m 225 = (src : ℤ))
    (high : 257 < src) (data : Pilot.B.Tagged m src (List.ofFn x))
    (room : src + blockSize q c p ≤ w.hi)
    (wi : indexSize q c p ≤ (w.env 0).width) (wu : h p ≤ (w.env 0).width) :
    Runs w rollText m (ticks (blockSize q c p)) writes (fun v =>
      OutputAt m v q c p src x ∧
      let a := IntegerSampler.plan q c (1 / 2 ^ p)
      test q c p (v 240).toNat (v 241).toNat =
        a.attempt (Scalar.unpack a.indexBits a.h (Scalar.reindex (blockSize_eq hq c p) x))) := by
  have bound : Bounds w src (indexSize q c p) (h p) := ⟨high, room, max_le wi wu⟩
  exact (roll_runs bound hdr base data).result fun _ _ out => ⟨out, out.attempt hq⟩

/-- Link an arbitrary certified consumer at the return address. Its budget
and writes are accounted for separately. -/
theorem roll_then {next : Text} {k : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (bound : Bounds w src (indexSize q c p) (h p)) (hdr : Header m q c p)
    (base : m 225 = (src : ℤ)) (data : Pilot.B.Tagged m src (List.ofFn x))
    (cont : ∀ v, SameOutside writes m v → OutputAt m v q c p src x → Runs w next v k E post) :
    Runs w (.seq rollText next) m (ticks (blockSize q c p) + k) (writes ∪ E) post :=
  (roll_runs bound hdr base data).seq cont

/-- For any prefix of consecutive placements, the memory trace is realized
by the actual program at the predicted PC and fuel. The proof joins physical
spans, including all prefix bounds and the caller-dependent time price. -/
theorem ReadTrace.placed_prefix {P : Program} {s : State} {n j : ℕ}
    {tape : Scalar.Tape (n * blockSize q c p)} {M : ℕ → Memory}
    (tr : ReadTrace w s.mem q c p src tape M) (hj : j ≤ n) (live : s.halted = false)
    (placed : ∀ i < j, At P (s.pc + i * 38) (fragment ctl (lowered rollText) (s.pc + i * 38))) :
    ∃ z : State, z.mem = M j ∧ z.pc = s.pc + j * 38 ∧ z.halted = false ∧
      WritePrefix P s (j * ticks (blockSize q c p)) writes ∧
      Span w P.length P s z (j * ticks (blockSize q c p)) := by
  induction j with
  | zero =>
    simp only [zero_mul, Nat.add_zero]
    exact ⟨s, tr.start.symm, rfl, live, fun _ hk => (Nat.not_lt_zero _ hk).elim,
      ⟨rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim, by simp⟩⟩
  | succ j ih =>
    obtain ⟨v, mem, pc, running, stores, span⟩ :=
      ih (by omega) (fun i hi => placed i (by omega))
    have here : At P v.pc (fragment ctl (lowered rollText) v.pc) := by
      rw [pc]
      exact placed j (Nat.lt_succ_self _)
    have path := tr.path ⟨j, hj⟩
    obtain ⟨z, hz, exitPc, exitLive, runAt⟩ := path.steps v mem
    have tail := runAt P running here P.length (placement_limit here)
    have pre := path.stores P v mem running here
    rw [Nat.succ_mul, Nat.succ_mul]
    refine ⟨z, hz, ?_, exitLive running, writePrefix_append span.run stores pre, span.join tail⟩
    rw [exitPc, rollText_size, pc, Nat.add_assoc]

end CVPRelease.Roll
