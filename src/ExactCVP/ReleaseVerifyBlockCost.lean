import ExactCVP.ReleaseVerifyBlockAccess

/-!
# Exact billing at the placed site

In addition to the uniform width estimate, the short path has a closed
logarithmic bill. The candidate path is charged the sum of opcode prices
in the successive physical memories, including the three indirect loads.
-/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N base v : ℕ} {W : Window} {hN : 0 < N} {x : Block N}
  {H : Program} {s t : State}

/-- Flattening the candidate arm leaves the actual placed code unchanged. -/
def candidateOps : Ops := digitOps ++ baseOps ++ addressOps ++ loadOps ++ sumOps ++ compareOps

theorem code_eq (pc : ℕ) : code pc =
    abortCode pc ++ fragment ctl (lowered (block candidateOps)) (pc+4) := rfl

theorem candidate_det : ∀ op ∈ candidateOps, ∀ a, op.lower bank 0 ≠ .fairBit a := by
  simp [candidateOps, digitOps, baseOps, addressOps, loadOps, sumOps, compareOps, Named.Op.lower]

/-- Deterministic execution is sufficient to recover the exact instruction
charges from a placed block, independently of the chosen width envelope. -/
theorem block_time {os : Ops} (det : ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (live : s.halted = false) (here : At H s.pc (fragment ctl (lowered (block os)) s.pc))
    (path : run H os.length s = PMF.pure t) :
    t.time = s.time + Clear.blockCharge os s.mem := by
  induction os generalizing s with
  | nil =>
    have eq : t = s := (PMF.mem_support_pure_iff ..).mp (by
      change t ∈ (run H ([] : Ops).length s).support
      rw [path, PMF.mem_support_pure_iff])
    subst t
    rfl
  | cons op os ih =>
    let c := Deterministic.atom ctl (op.lower bank 0) (det op List.mem_cons_self)
    have first : run H 1 s = PMF.pure (c.result s) := c.correct H s live here.first
    rw [List.length_cons, Nat.add_comm, run_add, first, PMF.pure_bind] at path
    have tail := ih (s := c.result s) (fun o ho => det o (List.mem_cons_of_mem _ ho))
      (c.result_running s live) here.second path
    rw [tail, Clear.blockCharge, ← Nat.add_assoc]
    rfl

theorem Return.candidate_time (ret : Return W hN base x (some v) H s t)
    (flag : s.mem 246 = 1) (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    t.time = s.time + (10 + addressBits (s.pc+4) + Clear.blockCharge candidateOps s.mem) := by
  rw [code_eq] at here
  have head : H[s.pc]? = some (.jmpPos 246 (s.pc+4)) := here 0 (by simp [abortCode])
  let a := testState 246 (s.pc+4) s
  have dest : a.pc = s.pc+4 := by simp [a, testState_pc, flag]
  have body : At H a.pc (fragment ctl (lowered (block candidateOps)) a.pc) := by
    rw [dest]
    exact here.right
  have path : run H (1+candidateOps.length) s = PMF.pure t := ret.run_eq
  rw [run_add, test_run live head, PMF.pure_bind] at path
  have bill := block_time (s := a) candidate_det rfl body path
  have clock : a.time = s.time + (1 + addressBits 246 + addressBits (s.pc+4) +
      bits (s.mem 246)) := rfl
  rw [bill, clock, flag]
  change s.time + (9 + addressBits (s.pc+4) + 1) + Clear.blockCharge candidateOps s.mem = _
  omega

/-- Both jump targets are billed, including the target of the untaken test. -/
def abortTime (pc : ℕ) := 40 + bitCount (pc+4) + bitCount (pc+32)

/-- A complete short execution from the flag alone. No table, size, value
register, well-formedness proof or upper bound on initial memory is needed. -/
theorem abort_placed (N : ℕ) (flag : s.mem 246 = 0) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) :
    ∃ t : State, Clear.Path H s t 4 (abortTime s.pc) {250,256} ∧
      t.pc = s.pc+32 ∧ t.mem = (s.mem.update 250 0).update 256 1 ∧
      BlockABI.Result (N := N) t.mem none ∧ BlockABI.observe N t.mem = none ∧
      PrefixIn text s.mem 4 {250,256} := by
  have head : H[s.pc]? = some (.jmpPos 246 (s.pc+4)) := here 0 (by rw [code_length]; decide)
  let a := testState 246 (s.pc+4) s
  have pa : a.pc = s.pc+1 := by simp [a, testState_pc, flag]
  have op₁ : H[a.pc]? = some (.const 250 0) := by
    rw [pa]
    exact here 1 (by rw [code_length]; decide)
  let b := constState a 250 0
  have pb : b.pc = s.pc+2 := congrArg Nat.succ pa
  have op₂ : H[b.pc]? = some (.const 256 1) := by
    rw [pb]
    exact here 2 (by rw [code_length]; decide)
  let c := constState b 256 1
  have pc : c.pc = s.pc+3 := congrArg Nat.succ pb
  have op₃ : H[c.pc]? = some (.jmpPos 256 (s.pc+32)) := by
    rw [pc]
    exact here 3 (by rw [code_length]; decide)
  have ctrl : c.mem 256 = 1 := by change (_ : Memory).update 256 1 256 = 1; simp
  let z := testState 256 (s.pc+32) c
  have r₁ : run H 1 a = PMF.pure b := (run_one H a).trans (step_const H a 250 0 rfl op₁)
  have r₂ : run H 1 b = PMF.pure c := (run_one H b).trans (step_const H b 256 1 rfl op₂)
  have entire : run H (1+(1+(1+1))) s = PMF.pure z := by
    rw [run_add, test_run live head, PMF.pure_bind, run_add, r₁, PMF.pure_bind,
      run_add, r₂, PMF.pure_bind, test_run rfl op₃]
  have clock : z.time = s.time + abortTime s.pc := by
    change s.time + (9 + addressBits (s.pc+4) + bits (s.mem 246)) + 9 + 11 +
      (10 + addressBits (s.pc+32) + bits (c.mem 256)) = _
    rw [flag, ctrl, abortTime, bitCount_eq, bitCount_eq]
    change s.time + (9 + addressBits (s.pc+4) + 0) + 9 + 11 +
      (10 + addressBits (s.pc+32) + 1) = _
    omega
  have pre := (abort_checked (W := window 0 0 0) (by decide) flag).path.writes
  have out : BlockABI.Result (N := N) z.mem none := by
    change ((s.mem.update 250 0).update 256 1) 250 = 0
    simp
  exact ⟨z, ⟨entire, rfl, clock, pre H s rfl live here⟩,
    by simp [z, testState_pc, ctrl], rfl, out, BlockABI.observe_result _ out, pre⟩

#print axioms candidateOps
#print axioms code_eq
#print axioms abortTime
#print axioms Return.candidate_time
#print axioms abort_placed

end CVPRelease.VerifyBlock
