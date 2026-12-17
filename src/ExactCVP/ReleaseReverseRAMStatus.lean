import ExactCVP.ReleaseReverseRAMSchedule

/-! # Stopping reason at the actual handoff to the store -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)
open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

variable {P : Program} {s v z : State} {target fuel start len : ℕ}

open ScalarBounds (attempts coinBits)
open IntegerReverse (attemptAt timeoutAt)
open CenterRAM (chunkBase chunkInput)

/-- A physical roll is exactly the reference test, including the case
where the decoded index is outside the proposal window. -/
theorem slot_eq {q : ℚ} (hq : 0 < q) (c : ℚ) {b : ℕ} (tape : Scalar.Tape b)
    (j : Fin (attempts p)) :
    ScalarLoop.slot (q := q) (c := c) (p := p)
      (IntegerReverse.takeBits (SamplingABI.tapeSize q c p) tape) j =
      attemptAt p q c tape j := by
  let read (s size : ℕ) (lo : ℤ) :=
    let chunk := Scalar.chunk (w := s + coinBits p)
      (IntegerReverse.takeBits (attempts p * (s+coinBits p)) tape) j
    IntegerReverse.testWords size (fun i => lo + i)
      (IntegerSampler.ticket q c (coinBits p)) (Scalar.unpack s (coinBits p) chunk)
  have hi : SamplingABI.indexSize q c p = ScalarBounds.indexBits q c p :=
    Nat.add_right_cancel (CenterRAM.blockSize_eq hq c p)
  have hc : SamplingABI.count q c p = ScalarBounds.count q c p := by
    rw [SamplingABI.count_eq hq, ScalarBounds.count_eq hq, ScalarBounds.scalarBudgetT_eq]
  have hl : SamplingABI.lo q c p = ScalarBounds.lower c (ScalarBounds.radius q p) := by
    rw [SamplingABI.lo_eq hq, ScalarBounds.radius_eq hq, ScalarBounds.lower_eq,
      ScalarBounds.scalarBudgetT_eq]
  change read (SamplingABI.indexSize q c p) (SamplingABI.count q c p) (SamplingABI.lo q c p) =
    read (ScalarBounds.indexBits q c p) (ScalarBounds.count q c p)
      (ScalarBounds.lower c (ScalarBounds.radius q p))
  rw [hi, hc, hl]

variable {i : Fin k}

theorem Call.positive (h : Call W P x a H Y i v z len) : 0 < x.q i := h.ready.fields.positive i

/-- Recover the scalar ABI certificate for the very same return memory
using uniqueness of the instruction count of a returning fragment. -/
theorem Call.scalar (h : Call W P x a H Y i v z len) :
    ScalarLoop.Result h.positive (chunkBase a.src w p i)
      (chunkInput w p x.q x.c x.tape i) z.mem := by
  obtain ⟨m, n, path, _, sample, _⟩ := CenterRAM.call_runs h.ready.start.1 h.ready.start.2
  obtain rfl := Attempt.steps_unique path h.path
  obtain ⟨u, mem, _, _, actual⟩ := path v rfl
  have same := ExpLoop.same_state ((actual P h.live h.code _ le_rfl).run.symm.trans h.span.run)
  rw [same] at mem
  rw [mem]
  exact sample.result

theorem Call.slot (h : Call W P x a H Y i v z len) (j : Fin (attempts p)) :
    ScalarLoop.slot (chunkInput w p x.q x.c x.tape i) j =
      attemptAt p (x.q i) (x.c i (before i x.out))
        (Scalar.chunk (w := tapeBound w p) x.tape i) j :=
  slot_eq (h.positive) _ _ _

theorem Call.status_zero (h : Call W P x a H Y i v z len) :
    z.mem 242 = 0 ↔ timeoutAt w p x.q x.c x.tape i = true := by
  rw [h.scalar.status_zero_iff]
  exact (forall_congr' (fun j => by rw [h.slot j])).trans
    (IntegerReverse.timedOut_iff (h.positive) p (x.c i (before i x.out))
      (Scalar.chunk (w := tapeBound w p) x.tape i)).symm

/-- The fallback charges all trials, including all overflows, and uses
the lower tie convention for the center at this particular suffix. -/
theorem Call.exhausted (h : Call W P x a H Y i v z len)
    (ht : timeoutAt w p x.q x.c x.tape i = true) :
    let c := x.c i (before i x.out)
    let t := Scalar.chunk (w := tapeBound w p) x.tape i
    (∀ j, attemptAt p (x.q i) c t j = none) ∧ z.mem 242 = 0 ∧
      z.mem 246 = (attempts p : ℤ) ∧ z.mem 244 = ScalarBounds.nearest c ∧
      z.mem 225 = ((chunkBase a.src w p i + IntegerReverse.needed p (x.q i) c : ℕ) : ℤ) := by
  intro c t
  have all := (IntegerReverse.program_timeout h.ready.fields.positive x.tape i ht).1
  obtain ⟨flag, val, count, cursor⟩ := h.scalar.exhausted (fun j => by rw [h.slot]; exact all j)
  rw [CenterRAM.tapeSize_eq (h.positive)] at cursor
  exact ⟨all, flag, count, val, cursor⟩

/-- Acceptance, even on the last slot or at the mode, leaves status
one and the accepted payload both in 243 and in the store source 244. -/
theorem Call.accepted (h : Call W P x a H Y i v z len)
    (ht : timeoutAt w p x.q x.c x.tape i = false) :
    let test := attemptAt p (x.q i) (x.c i (before i x.out))
      (Scalar.chunk (w := tapeBound w p) x.tape i)
    ∃ j : Fin (attempts p), (∀ l, l < j → test l = none) ∧ test j = some (x.out i) ∧
      z.mem 242 = 1 ∧ z.mem 243 = x.out i ∧ z.mem 244 = x.out i ∧
      z.mem 246 = ((j.val+1 : ℕ) : ℤ) := by
  intro test
  obtain ⟨j, prev, win, _⟩ := IntegerReverse.accepted_result (h.positive)
    (x.c i (before i x.out)) (Scalar.chunk (w := tapeBound w p) x.tape i) ht
  have hit : test j = some (x.out i) := by
    rw [Problem.out, IntegerReverse.program_apply]
    exact win
  obtain ⟨flag, val, out, count, _⟩ := h.scalar.success (i := j) (k := x.out i)
    (fun l hl => by rw [h.slot]; exact prev l hl) (by rw [h.slot]; exact hit)
  exact ⟨j, prev, hit, flag, val, out, count⟩

#print axioms slot_eq
#print axioms Call.scalar
#print axioms Call.status_zero
#print axioms Call.exhausted
#print axioms Call.accepted

end CVPRelease.ReverseRAM
