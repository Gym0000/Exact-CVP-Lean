import ExactCVP.ReleaseRollTape

/-!
# Repeated calls on one flat tape

A trace records a memory at each call boundary. Each adjacent pair is
certified by the same fixed text. The trace is a proof witness and uses
no machine storage. Any prefix can be used without executing later calls.
-/

namespace CVPRelease.Roll
open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI GDD.Sampling

/-- Capacity for n blocks with only a single word of operand width. -/
structure TapeBounds (w : Window) (src s t n : ℕ) : Prop where
  high : 257 < src
  end_le : src + n * (s + t) ≤ w.hi
  wide : max s t ≤ (w.env 0).width

variable {w : Window} {src s t n : ℕ}

theorem TapeBounds.atBlock (bound : TapeBounds w src s t n) (i : Fin n) :
    Bounds w (src + i.val * (s + t)) s t := by
  have high := bound.high
  refine ⟨by omega, ?_, bound.wide⟩
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans bound.end_le

/-- The invariant after j calls. The tape remains based at the original
address while register 225 addresses the first as yet unconsumed tag. -/
structure Resident (m : Memory) (q c : ℚ) (p src : ℕ) {n : ℕ}
    (x : Scalar.Tape (n * blockSize q c p)) (j : ℕ) : Prop where
  header : Header m q c p
  cursor : m 225 = ((src + j * blockSize q c p : ℕ) : ℤ)
  data : Pilot.B.Tagged m src (List.ofFn x)

variable {m v : Memory} {q c : ℚ} {p j : ℕ} {x : Scalar.Tape (n * blockSize q c p)}

theorem Resident.start (hdr : Header m q c p) (base : m 225 = (src : ℤ))
    (data : Pilot.B.Tagged m src (List.ofFn x)) : Resident m q c p src x 0 :=
  ⟨hdr, by simpa only [zero_mul, Nat.add_zero] using base, data⟩

theorem Resident.suffix (r : Resident m q c p src x j) :
    Pilot.B.Tagged m (src + j * blockSize q c p) ((List.ofFn x).drop (j * blockSize q c p)) :=
  tagged_drop r.data _

theorem Resident.next (i : Fin n) (r : Resident m q c p src x i.val) (high : 257 < src)
    (fr : SameOutside writes m v)
    (out : OutputAt m v q c p (src + i.val * blockSize q c p) (Scalar.chunk x i)) :
    Resident v q c p src x (i.val + 1) := by
  refine ⟨out.header, ?_, tags_of_frame fr high r.data⟩
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact out.cursor

/-- A caller may invoke this at any slot, whether or not an earlier test
succeeded. There is no reinitialization premise for any temporary register. -/
theorem chunk_runs (bound : TapeBounds w src (indexSize q c p) (h p) n)
    (i : Fin n) (r : Resident m q c p src x i.val) :
    Runs w rollText m (ticks (blockSize q c p)) writes (fun v =>
      OutputAt m v q c p (src + i.val * blockSize q c p) (Scalar.chunk x i) ∧
      Resident v q c p src x (i.val + 1)) := by
  apply (roll_runs (bound.atBlock i) r.header r.cursor (tagged_chunk r.data i)).result
  exact fun _ fr out => ⟨out, r.next i bound.high fr out⟩

/-- M j is the actual memory after j complete calls. -/
structure ReadTrace (w : Window) (m : Memory) (q c : ℚ) (p src : ℕ) {n : ℕ}
    (x : Scalar.Tape (n * blockSize q c p)) (M : ℕ → Memory) : Prop where
  start : M 0 = m
  ready : ∀ j, j ≤ n → Resident (M j) q c p src x j
  path : ∀ i : Fin n, Path w rollText (M i.val) (M (i.val + 1)) (ticks (blockSize q c p))
  output : ∀ i : Fin n, OutputAt (M i.val) (M (i.val + 1)) q c p
    (src + i.val * blockSize q c p) (Scalar.chunk x i)

/-- Iterate the exact single-call theorem. Choice is used only to name
intermediate memories of the certified deterministic executions. -/
theorem read_trace (bound : TapeBounds w src (indexSize q c p) (h p) n)
    (hdr : Header m q c p) (base : m 225 = (src : ℤ))
    (data : Pilot.B.Tagged m src (List.ofFn x)) :
    ∃ M, ReadTrace w m q c p src x M := by
  have one (j : ℕ) (u : Memory) :
      ∃ v, ∀ hj : j < n, Resident u q c p src x j →
        Path w rollText u v (ticks (blockSize q c p)) ∧
        OutputAt u v q c p (src + j * blockSize q c p) (Scalar.chunk x ⟨j, hj⟩) := by
    by_cases ok : j < n ∧ Resident u q c p src x j
    · let i : Fin n := ⟨j, ok.1⟩
      obtain ⟨v, steps, out, fr, pre⟩ := roll_exact (bound.atBlock i)
        ok.2.header ok.2.cursor (tagged_chunk ok.2.data i)
      exact ⟨v, fun _ _ => ⟨⟨steps, fr, pre⟩, out⟩⟩
    · exact ⟨u, fun hj r => (ok ⟨hj, r⟩).elim⟩
  choose next step using one
  let M : ℕ → Memory := Nat.rec (motive := fun _ => Memory) m next
  have ready (j : ℕ) (hj : j ≤ n) : Resident (M j) q c p src x j := by
    induction j with
    | zero => exact Resident.start hdr base data
    | succ j ih =>
      have r := ih (by omega)
      obtain ⟨path, out⟩ := step j (M j) hj r
      exact r.next ⟨j, hj⟩ bound.high path.frame out
  exact ⟨M, rfl, ready, fun i => (step _ (M i.val) i.isLt (ready _ i.isLt.le)).1,
    fun i => (step _ (M i.val) i.isLt (ready _ i.isLt.le)).2⟩

variable {M : ℕ → Memory}

theorem ReadTrace.frame (tr : ReadTrace w m q c p src x M) (hj : j ≤ n) :
    SameOutside writes m (M j) := by
  induction j with
  | zero => rw [tr.start]; exact SameOutside.refl _ _
  | succ j ih => exact (ih (by omega)).trans (tr.path ⟨j, hj⟩).frame

/-- List of word pairs observed immediately after each physical call. -/
def observations (M : ℕ → Memory) (n : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin n => ((M (i.val + 1) 240).toNat, (M (i.val + 1) 241).toNat)

theorem ReadTrace.observations_eq (tr : ReadTrace w m q c p src x M) :
    observations M n =
      (Scalar.blocks (Scalar.unpack (indexSize q c p) (h p)) n x).map
        (fun r => (r.1.val, r.2.val)) := by
  simp only [observations, Scalar.blocks, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => (tr.output i).values)

private theorem first_map {α β : Type} (f : α → β) (a : β → Option ℤ) (z : ℤ) (xs : List α) :
    firstAccepted a z (xs.map f) = firstAccepted (fun r => a (f r)) z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, firstAccepted_cons_eq, firstAccepted_cons_eq, ih]

/-- On a full reserved tape, first acceptance applied to the physical
register pairs is the plan's run, including its counter and fallback. -/
theorem ReadTrace.plan_run_eq {tape : Scalar.Tape (tapeSize q c p)}
    (tr : ReadTrace w m q c p src (n := ScalarBounds.attempts p) tape M) (hq : 0 < q) :
    firstAccepted (fun r : ℕ × ℕ => test q c p r.1 r.2) (ScalarBounds.nearest c)
      (observations M (ScalarBounds.attempts p)) =
    (IntegerSampler.plan q c (1 / 2 ^ p)).run (Scalar.reindex (tape_eq hq c p) tape) := by
  rw [tr.observations_eq, first_map, plan_run hq]

end CVPRelease.Roll
