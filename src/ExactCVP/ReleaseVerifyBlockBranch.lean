import ExactCVP.ReleaseVerifyBlockCandidate

/-! # The entry test, the short abort path and the full access schedule -/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Chunks (indirect)

variable {N base v : ℕ} {W : Window} {x : Block N} {m u : Memory}
  {P : Program} {s : State}

/-- The four instructions fetched on abort, indexed by elapsed ticks. -/
def abortCode (pc : ℕ) : Program :=
  [.jmpPos 246 (pc+4), .const 250 0, .const 256 1, .jmpPos 256 (pc+32)]

/-- The jump bypasses every use of 245, 210, 212 and the indirect loads.
This statement quantifies over the support of the actual caller program. -/
theorem abort_fetch (flag : s.mem 246 = 0) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) :
    ∀ j < 4, ∀ z ∈ (run P j s).support, z.pc = s.pc+j ∧ P[z.pc]? = (abortCode s.pc)[j]? := by
  have fetch (j : ℕ) (hj : j < 4) : P[s.pc+j]? = (abortCode s.pc)[j]? := by
    rw [here j (by rw [code_length]; omega)]
    interval_cases j <;> rfl
  have head : P[s.pc]? = some (.jmpPos 246 (s.pc+4)) := fetch 0 (by decide)
  let a := testState 246 (s.pc+4) s
  have pc₁ : a.pc = s.pc+1 := by simp [a, testState_pc, flag]
  have op₁ : P[a.pc]? = some (.const 250 0) := pc₁.symm ▸ fetch 1 (by decide)
  let b := constState a 250 0
  have pc₂ : b.pc = s.pc+2 := congrArg Nat.succ pc₁
  have op₂ : P[b.pc]? = some (.const 256 1) := pc₂.symm ▸ fetch 2 (by decide)
  let c := constState b 256 1
  have pc₃ : c.pc = s.pc+3 := congrArg Nat.succ pc₂
  have r₁ : run P 1 s = PMF.pure a := test_run live head
  have r₂ : run P (1+1) s = PMF.pure b := by
    rw [run_add, r₁, PMF.pure_bind, run_one, step_const P a 250 0 rfl op₁]
  have r₃ : run P (1+1+1) s = PMF.pure c := by
    rw [run_add, r₂, PMF.pure_bind, run_one, step_const P b 256 1 rfl op₂]
  intro j hj z hz
  suffices pc : z.pc = s.pc+j from ⟨pc, by rw [pc, fetch j hj]⟩
  interval_cases j
  · obtain rfl : z = s := (PMF.mem_support_pure_iff ..).mp hz
    rfl
  · rw [r₁, PMF.mem_support_pure_iff] at hz
    exact hz.symm ▸ pc₁
  · change z ∈ (run P (1+1) s).support at hz
    rw [r₂, PMF.mem_support_pure_iff] at hz
    exact hz.symm ▸ pc₂
  · change z ∈ (run P (1+1+1) s).support at hz
    rw [r₃, PMF.mem_support_pure_iff] at hz
    exact hz.symm ▸ pc₃

theorem abort_addresses (flag : s.mem 246 = 0) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (j : ℕ) (hj : j < 4) (z : State)
    (hz : z ∈ (run P j s).support) :
    indirect z.mem P[z.pc]? = none ∧
    P[z.pc]?.map (memoryAddresses z.mem) = some [if j = 0 then 246 else if j = 1 then 250 else 256] := by
  rw [(abort_fetch flag live here j hj z hz).2]
  interval_cases j <;> exact ⟨rfl, rfl⟩

/-- No bound, initialization or representation of any data is required on abort. -/
theorem abort_checked (top : 256 < W.hi) (flag : m 246 = 0) :
    Checked W text m ((m.update 250 0).update 256 1) {250,256} (List.replicate 4 none) := by
  have off : ¬0 < m 246 := by omega
  have wide : bits (m 246) ≤ (W.env 0).width := by rw [flag]; exact Nat.zero_le _
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W abortOps m := by
    simp [abortOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, zero]
    omega
  have dest : writesIn {250,256} abortOps m := by
    simp [abortOps, writesIn, Named.Op.lower, Op.writeAddress]
  have path := (Writer.block_trace abortOps safe dest).ifNonpos
    (r := r[246]) (a := candidate) off top wide (by change 256 ∈ _; simp)
  refine ⟨⟨path.steps, path.frame, path.writes⟩, ?_⟩
  intro H z hm live here j hj y hy
  have small : j < 4 := hj
  rw [List.getElem_replicate]
  exact (abort_addresses (hm.symm ▸ flag) live here j small y hy).1

/-- The positive branch jumps directly into the prepared arm. No control
word is modified on this path by the jump. -/
theorem Checked.enabled {l : Edge.Log} (h : Checked W candidate m u writes l)
    (top : 256 < W.hi) (flag : m 246 = 1) : Checked W text m u writes (none :: l) := by
  have on : 0 < m 246 := by omega
  have wide : bits (m 246) ≤ (W.env 0).width := by rw [flag]; exact Writer.word_one W
  have body : Build.Trace W writes candidate m u l.length :=
    ⟨h.path.steps, h.path.frame, h.path.writes⟩
  have path := body.ifPos (r := r[246]) (b := block abortOps) on top wide
  constructor
  · rw [List.length_cons, Nat.add_comm]
    exact ⟨path.steps, path.frame, path.writes⟩
  · intro H z hm live here
    have placed : At H z.pc
        (fragment ctl (.ifPos 246 (lowered candidate) (lowered (block abortOps))) z.pc) := here
    obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
    let a := testState 246 (z.pc+(lowered (block abortOps)).size+3) z
    have pc : a.pc = z.pc+(lowered (block abortOps)).size+3 := by
      simp [a, testState_pc, hm, on]
    exact (Chunks.Follows.jump head).append (test_run live head) (h.access H a hm rfl (pc ▸ branch))

/-- Each element describes one physical tick, including all transfers. -/
def schedule (hN : 0 < N) (base : ℕ) (x : Block N) : Option ℕ → Edge.Log
  | none => List.replicate 4 none
  | some a => none :: candidateLog base x (decode hN a)

theorem schedule_length (hN : 0 < N) (base : ℕ) (x : Block N) (r : Option ℕ) :
    (schedule hN base x r).length = ticks r := by cases r <;> rfl

/-- The input protocol puts no constraint on register 245 in the abort case. -/
def Supply (m : Memory) : Option ℕ → Prop
  | none => m 246 = 0
  | some a => m 246 = 1 ∧ m 245 = (a : ℤ)

/-- A sufficient interface for either path, with all data obligations
confined to the candidate case. -/
def Ready (W : Window) (hN : 0 < N) (base : ℕ) (x : Block N) (r : Option ℕ) (m : Memory) : Prop :=
  256 < W.hi ∧ Supply m r ∧ ∀ a, r = some a →
    Room W base N ∧ Separate base (decode hN a) ∧ Widths W x (decode hN a) a ∧
    m 210 = (N : ℤ) ∧ m 212 = (base : ℤ) ∧ BlockABI.Encoded m base x

theorem checked {hN : 0 < N} {r : Option ℕ} (start : Ready W hN base x r m) :
    ∃ u, Checked W text m u writes (schedule hN base x r) ∧
      BlockABI.Result u (verify hN x r) := by
  obtain ⟨top, flag, need⟩ := start
  cases r with
  | none =>
    have sub : ({250,256} : Finset ℕ) ⊆ writes := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_writes]
      omega
    refine ⟨_, (abort_checked top flag).mono sub, ?_⟩
    change ((m.update 250 0).update 256 1) 250 = 0
    simp
  | some a =>
    obtain ⟨room, free, width, dim, ptr, encoded⟩ := need a rfl
    obtain ⟨on, word⟩ := flag
    obtain ⟨z, path, out, _⟩ := candidate_checked hN room free width dim ptr encoded word
    exact ⟨z, path.enabled top on, out⟩

#print axioms abortCode
#print axioms abort_fetch
#print axioms abort_addresses
#print axioms abort_checked
#print axioms schedule
#print axioms checked

end CVPRelease.VerifyBlock
