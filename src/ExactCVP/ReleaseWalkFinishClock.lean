import ExactCVP.ReleaseWalkFinishPlaced

/-!
# Exact clock at the live return

The height and address polynomial bounds the charge at every valid
cursor. Here we also recover the precise bill, including the targets of
untaken jumps. Each arithmetic block is billed in its own entry memory.
-/

namespace CVPRelease.WalkFinish

open WalkState CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory Program bits addressBits instructionCost run run_one run_add constState step_const)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N P base dst h r : ℕ} {x : Block N} {s : State} {z t : Machine} {H : Program}
  {out : Option (Coord N)}

/-- The literal one is written before both uses. Only the entry phase
and encoded best contribute data-dependent costs. -/
theorem prepare_charge (m : Memory) :
    Clear.blockCharge prepareOps m = 53 + bits (m 255) + bits (m 249) := by
  simp [prepareOps, Clear.blockCharge, Named.Op.lower, Op.eval, Op.instruction,
    instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply]
  change 7 + (22 + bits (m 255) + 1 + (22 + bits (m 249) + 1)) = _
  omega

/-- Even on a rejected candidate, the sanitizer reads no old coordinate.
This is the operand list of the actual lowered instructions in any memory. -/
theorem sanitize_operands (pc : ℕ) (m : Memory) :
    (fragment ctl (lowered sanitize) pc).map (operands m) =
      [[m 250], [0], [0], [0], [1], [m 256]] := rfl

/-- Both targets are the same absolute return address. -/
def sanitizeTime (pc : ℕ) : Option (Coord N) → ℕ
  | none => 58 + 2*VerifyBlock.bitCount (pc+6)
  | some _ => 10 + VerifyBlock.bitCount (pc+6)

theorem sanitize_clock (result : BlockABI.Result z.mem out) (live : z.halted = false)
    (here : At H z.pc (fragment ctl (lowered sanitize) z.pc))
    (path : run H (sanitizeTicks out) z = PMF.pure t) :
    t.time = z.time + sanitizeTime z.pc out := by
  have head : H[z.pc]? = some (.jmpPos 250 (z.pc+6)) := here 0 (by change _ < 6; decide)
  let a := testState 250 (z.pc+6) z
  have first : run H 1 z = PMF.pure a := test_run live head
  have clock : a.time = z.time + (9 + addressBits (z.pc+6) + bits (z.mem 250)) := rfl
  cases out with
  | some p =>
    have eq : t = a := (PMF.mem_support_pure_iff ..).mp (by
      rw [← first, show run H 1 z = PMF.pure t from path, PMF.mem_support_pure_iff])
    rw [eq, clock, result.1, sanitizeTime, VerifyBlock.bitCount_eq]
    change z.time + (9 + addressBits (z.pc+6) + 1) = _
    omega
  | none =>
    change z.mem 250 = 0 at result
    have pa : a.pc = z.pc+1 := by simp [a, testState_pc, result]
    let b := constState a 251 0
    let c := constState b 252 0
    let d := constState c 253 0
    let e := constState d 256 1
    let y := testState 256 (z.pc+6) e
    have pb : b.pc = z.pc+2 := congrArg Nat.succ pa
    have pc : c.pc = z.pc+3 := congrArg Nat.succ pb
    have pd : d.pc = z.pc+4 := congrArg Nat.succ pc
    have pe : e.pc = z.pc+5 := congrArg Nat.succ pd
    have op₁ : H[a.pc]? = some (.const 251 0) := pa.symm ▸ here 1 (by change _ < 6; decide)
    have op₂ : H[b.pc]? = some (.const 252 0) := pb.symm ▸ here 2 (by change _ < 6; decide)
    have op₃ : H[c.pc]? = some (.const 253 0) := pc.symm ▸ here 3 (by change _ < 6; decide)
    have op₄ : H[d.pc]? = some (.const 256 1) := pd.symm ▸ here 4 (by change _ < 6; decide)
    have op₅ : H[e.pc]? = some (.jmpPos 256 (z.pc+6)) := pe.symm ▸ here 5 (by change _ < 6; decide)
    have r₁ : run H 1 a = PMF.pure b := (run_one ..).trans (step_const H a 251 0 rfl op₁)
    have r₂ : run H 1 b = PMF.pure c := (run_one ..).trans (step_const H b 252 0 rfl op₂)
    have r₃ : run H 1 c = PMF.pure d := (run_one ..).trans (step_const H c 253 0 rfl op₃)
    have r₄ : run H 1 d = PMF.pure e := (run_one ..).trans (step_const H d 256 1 rfl op₄)
    have full : run H (1+(1+(1+(1+(1+1))))) z = PMF.pure y := by
      rw [run_add, first, PMF.pure_bind, run_add, r₁, PMF.pure_bind, run_add, r₂,
        PMF.pure_bind, run_add, r₃, PMF.pure_bind, run_add, r₄, PMF.pure_bind, test_run rfl op₅]
    have eq : t = y := (PMF.mem_support_pure_iff ..).mp (by
      rw [← full, show run H (1+(1+(1+(1+(1+1))))) z = PMF.pure t from path,
        PMF.mem_support_pure_iff])
    have ctrl : e.mem 256 = 1 := by change (d.mem.update 256 1) 256 = 1; simp
    rw [eq, sanitizeTime, VerifyBlock.bitCount_eq]
    change a.time + 9 + 9 + 9 + 11 + (10 + addressBits (z.pc+6) + bits (e.mem 256)) = _
    rw [clock, result, ctrl]
    change z.time + (9 + addressBits (z.pc+6) + 0) + 9 + 9 + 9 + 11 +
      (10 + addressBits (z.pc+6) + 1) = _
    omega

/-- The middle term charges exactly the verifier, starting three
instructions after entry. The candidate arm includes each indirect
load at its effective address. All three terms refer to the same run. -/
theorem Return.clock (hN : 0 < N) (fit : N ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed z.mem N P base dst h r) (enc : BlockABI.Encoded z.mem base x)
    (a : s.At h P z.mem) (valid : s.Valid h) (stop : s.phase ≠ .ask)
    (live : z.halted = false) (here : At H z.pc (code z.pc))
    (ret : Return H h base P z t (ticks s.candidate (verify hN x s.candidate))) :
    let middle := match s.candidate with
      | none => VerifyBlock.abortTime (z.pc+3)
      | some _ => 10 + addressBits (z.pc+7) +
          Clear.blockCharge VerifyBlock.candidateOps (evalBlock prepareOps z.mem)
    t.time = z.time + (53 + bits (z.mem 255) + bits (z.mem 249)) + middle +
      sanitizeTime (z.pc+35) (verify hN x s.candidate) := by
  intro middle
  have full : At H z.pc
      (fragment ctl (lowered (.seq (block prepareOps) (.seq VerifyBlock.text sanitize))) z.pc) :=
    here
  obtain ⟨u, mem, pc, running, spans⟩ := (prepare_path a valid base).steps z rfl
  have first := (spans H live full.first _ le_rfl).run
  have pay := Clear.block_time (prepare_safe a valid base) live full.first first
  rw [prepare_charge] at pay
  have rest : At H u.pc (fragment ctl (lowered (.seq VerifyBlock.text sanitize)) u.pc) := by
    rw [pc]
    exact full.second
  have input := ready hN fit high hx fixed enc a valid stop
  rw [← mem] at input
  obtain ⟨v, check⟩ := VerifyBlock.placed input (running live) rest.first
  have bill : v.time = u.time + middle := by
    unfold middle
    cases e : s.candidate with
    | none =>
      rw [e] at check input
      have eq := check.clock input.2.1 (running live) rest.first
      rw [pc] at eq
      exact eq
    | some v =>
      rw [e] at check input
      have eq := check.candidate_time input.2.1.1 (running live) rest.first
      rw [pc, mem] at eq
      exact eq
  have last : At H v.pc (fragment ctl (lowered sanitize) v.pc) := by
    rw [check.pc]
    exact rest.second
  have path := ret.run_eq
  rw [ticks, run_add, first, PMF.pure_bind, run_add, check.run_eq, PMF.pure_bind] at path
  rw [sanitize_clock check.result check.live last path, bill, pay, check.pc, pc]
  rfl

/-- An abort has no charge term involving any table entry or coordinate. -/
theorem Return.abort_clock (hN : 0 < N) (fit : N ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed z.mem N P base dst h r) (enc : BlockABI.Encoded z.mem base x)
    (a : s.At h P z.mem) (valid : s.Valid h) (abort : s.phase = .abort)
    (live : z.halted = false) (here : At H z.pc (code z.pc))
    (ret : Return H h base P z t 13) :
    t.time = z.time + 152 + addressBits (z.pc+7) + addressBits (z.pc+35) +
      2 * addressBits (z.pc+41) := by
  have cand : s.candidate = none := by simp [State.candidate, abort]
  have stop : s.phase ≠ .ask := by rw [abort]; decide
  have path : Return H h base P z t (ticks s.candidate (verify hN x s.candidate)) := by
    rw [cand]
    exact ret
  have pay := path.clock hN fit high hx fixed enc a valid stop live here
  rw [cand, a.phase, abort, a.best, valid.abort abort] at pay
  change t.time = z.time + (53 + 1 + 0) + VerifyBlock.abortTime (z.pc+3) +
    (58 + 2*VerifyBlock.bitCount (z.pc+41)) at pay
  simp only [VerifyBlock.abortTime, VerifyBlock.bitCount_eq] at pay
  change t.time = z.time + 54 + (40 + addressBits (z.pc+7) + addressBits (z.pc+35)) +
    (58 + 2 * addressBits (z.pc+41)) at pay
  omega

#print axioms prepare_charge
#print axioms sanitize_operands
#print axioms sanitizeTime
#print axioms sanitize_clock
#print axioms Return.clock
#print axioms Return.abort_clock

end CVPRelease.WalkFinish
