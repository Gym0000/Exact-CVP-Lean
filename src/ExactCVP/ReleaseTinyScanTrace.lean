import ExactCVP.ReleaseTinyScanWords

/-! # Word bounds along the deterministic execution of the unpadded image -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm (Instr deterministicState step run_one run_add run_halted step_deterministic)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open DigitRAM (WordTrace)

variable {p : Ports} {n w H d k : ℕ} {C : Table n} {b : Vec n} {m : Memory}
  {s z : State} {P : Program} {op : Instr}

theorem split_run (P : Program) (k : ℕ) (s : State) :
    run P (k+1) s = (step P s).bind (run P k) := rfl

theorem fetch_live (live : s.halted = false) (path : run P (k+1) s = PMF.pure z)
    (endLive : z.halted = false) : ∃ op, P[s.pc]? = some op := by
  cases fetch : P[s.pc]? with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have stop : step P s = PMF.pure {s with halted := true} := by
      simp [step, FasterSVP.RAM.step, live, fetch]
    rw [split_run, stop, PMF.pure_bind, run_halted _ _ _ rfl] at path
    have support : z ∈ (PMF.pure {s with halted := true}).support := by
      rw [path]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    rw [(PMF.mem_support_pure_iff _ _).mp support] at endLive
    contradiction

theorem image_step (live : s.halted = false) (fetch : (program 0)[s.pc]? = some op) :
    step (program 0) s = PMF.pure (deterministicState s op) := by
  have ok := valid_image fetch
  apply step_deterministic _ _ _ live fetch
  · rintro rfl
    cases ok
  · rintro _ rfl
    cases ok

theorem image_trace (live : s.halted = false) (path : run (program 0) k s = PMF.pure z)
    (endLive : z.halted = false) (init : Initialized d s)
    (bounds : PrefixBounds (program 0) s k H d) (hi : transferWidth n w ≤ d)
    (safe : ∀ j < k, ∀ v ∈ (run (program 0) j s).support,
      Allowed p w C b m (Chunks.indirect v.mem (program 0)[v.pc]?)) :
    WordTrace (program 0) s k (2*d+1) := by
  induction k generalizing s with
  | zero => intro j hj; omega
  | succ k ih =>
    obtain ⟨op, fetch⟩ := fetch_live live path endLive
    have ok := valid_image fetch
    have det := image_step live fetch
    have start : s ∈ (run (program 0) 0 s).support := (PMF.mem_support_pure_iff _ _).mpr rfl
    have access := safe 0 (Nat.succ_pos _) s start
    rw [fetch] at access
    have bound := bounds 0 (Nat.succ_pos _) s start live op fetch
    have bnd : Bounded d s op := ⟨reads bound ok init hi access, written bound ok hi access⟩
    have one : run (program 0) 1 s = PMF.pure (deterministicState s op) := (run_one ..).trans det
    rw [split_run, det, PMF.pure_bind] at path
    rw [Nat.add_comm]
    refine (WordTrace.single op live fetch one bnd.1 bnd.2).append one
      (ih rfl path (init.next ok bnd) ?_ ?_)
    · intro j hj v hv
      apply bounds (j+1) (Nat.succ_lt_succ hj) v
      rwa [split_run, det, PMF.pure_bind]
    · intro j hj v hv
      apply safe (j+1) (Nat.succ_lt_succ hj) v
      rwa [split_run, det, PMF.pure_bind]

/-- Relative start at zero gives a bound independent of code placement.
All memory, including initially unbounded scratch, is unchanged on entry. -/
theorem at_zero (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (live : s.halted = false) (pc : s.pc = 0) :
    WordTrace (program 0) s (ticks n) (dataBits p n w 102) := by
  obtain ⟨z, all⟩ := placed (concrete l w) h f (wide_enough ..) live
  have code : At (program 0) s.pc (program s.pc) := by rw [pc]; exact At.self _
  have e := all _ code 102 (by omega)
  have init : Initialized (wordBound p n w 102) s := by
    intro r hr
    rw [pc] at hr
    exact (List.not_mem_nil hr).elim
  exact image_trace live e.paid.1 e.live init e.paid.2.1 (transfer_le ..)
    (e.indirect_safe (concrete l w) h f (wide_enough ..) live code)

#print axioms image_trace
#print axioms at_zero

end CVPRelease.TinyScan
