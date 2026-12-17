import ExactCVP.ReleaseScoreFoldABI

/-! # Direct and indirect operands of a placed update -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open LinftySVP.Algorithm (run_add run_one step_const constState)
open Chunks (Access indirect)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {P : Program} {v : State}

/-- All data accesses of an absent call are confined to the flag and the
control word. This includes direct operands and needs no layout, width,
array, pointer, cache or dimension hypothesis. Both jump targets contribute
their actual bit lengths to the exact time increment. -/
theorem absent_charge (missing : v.mem 215 = 0) (live : v.halted = false)
    (code : At P v.pc (updateProgram v.pc)) :
    (∃ b, run P 3 v = PMF.pure b ∧ b.pc = v.pc+48 ∧ b.halted = false ∧
      b.mem = v.mem.update ctl 1 ∧
      b.time = v.time + 31 + (v.pc+3).size + (v.pc+48).size) ∧
    ∀ j < 3, ∀ u ∈ (run P j v).support, ∀ op, P[u.pc]? = some op →
      memoryAddresses u.mem op = [215] ∨ memoryAddresses u.mem op = [ctl] := by
  obtain ⟨head, _, back, _⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts code
  have test : P[v.pc]? = some (.jmpPos 215 (v.pc+3)) := head
  let x := testState 215 (v.pc+3) v
  have pc : x.pc = v.pc+1 := by simp [x, testState_pc, missing]
  have branch : At P x.pc [.const ctl 1, .jmpPos ctl (v.pc+48)] := by rw [pc]; exact back
  have fst : run P 1 v = PMF.pure x := test_run live test
  have mark : P[x.pc]? = some (.const ctl 1) := by simpa using branch 0 (by simp)
  have jump : P[(constState x ctl 1).pc]? = some (.jmpPos ctl (v.pc+48)) := by
    change P[x.pc+1]? = _
    simpa using branch 1 (by simp)
  have second : run P 2 v = PMF.pure (constState x ctl 1) := by
    rw [show 2 = 1+1 from rfl, run_add, fst, PMF.pure_bind, run_one, step_const _ _ _ _ rfl mark]
  constructor
  · refine ⟨transfer ctl (v.pc+48) x, ?_, transfer_pc .., rfl, rfl, ?_⟩
    · rw [show 3 = 1+2 from rfl, run_add, fst, PMF.pure_bind]
      exact run_transfer P ctl _ x rfl branch
    · change v.time + (1 + 8 + (v.pc+3).size + bits (v.mem 215)) + 11 +
        (1 + 9 + (v.pc+48).size + bits ((v.mem.update ctl 1) ctl)) = _
      rw [missing, show (v.mem.update ctl 1) ctl = 1 by simp]
      change v.time + (1 + 8 + (v.pc+3).size + 0) + 11 + (1 + 9 + (v.pc+48).size + 1) = _
      omega
  intro j hj u hu op hop
  interval_cases j
  · obtain rfl : u = v := (PMF.mem_support_pure_iff _ _).mp hu
    rw [test] at hop
    cases hop
    exact .inl rfl
  · rw [fst] at hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
    rw [mark] at hop
    cases hop
    exact .inr rfl
  · rw [second] at hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
    rw [jump] at hop
    cases hop
    exact .inr rfl

/-- Each actual load is from the initial cleared matrix, target, or
present candidate. An absent candidate cannot witness this predicate. -/
def Allowed (W : Window) (p q w m n : ℕ) (s : Memory) (c : Reply n) : Option Access → Prop
  | none => True
  | some (.write _ _) => False
  | some (.read i b) =>
      258 ≤ i ∧ i < W.hi ∧ s i = b ∧ bits b ≤ w ∧
        ∃ z, c = some z ∧ (i ∈ rg p (m*n) ∨ i ∈ rg q m ∨ i ∈ rg z.1 n)

theorem update_allowed (h : Inputs W p q w B t s) (cand : Candidate W w c s) (a : Reply n) :
    ∀ e ∈ updateLog p q B t a c, Allowed W p q w m n s c e := by
  have no : Allowed W p q w m n s c none := trivial
  cases c with
  | none => simp [updateLog, no]
  | some z =>
    have loc := (cand.payload z rfl).2.1
    have fit := (cand.payload z rfl).2.2
    rw [updateLog, List.forall_mem_append, List.forall_mem_append, scoreLog, List.forall_mem_append]
    refine ⟨by simp [no], ⟨by simp [no], coreLog_all no ?_ ?_ ?_⟩, ?_⟩
    · intro i j
      have mem := Edge.row_mem p i j
      have := mem_rg.mp mem
      have := h.xHigh
      have := h.xEnd
      exact ⟨by omega, by omega, h.xs i j, h.hx i j, z, rfl, .inl mem⟩
    · intro i
      have := h.vHigh
      have := h.vEnd
      exact ⟨by omega, by omega, h.vs i, h.hv i, z, rfl, .inr (.inl (mem_rg.mpr (by omega)))⟩
    · intro i
      have := loc.high
      have := loc.finish
      exact ⟨by omega, by omega, loc.data i, fit i, z, rfl, .inr (.inr (mem_rg.mpr (by omega)))⟩
    · cases a <;> simp [commitLog, no]

theorem update_indirect_safe (h : Inputs W p q w B t v.mem)
    (old : Winner W w B t a v.mem) (cand : Candidate W w c v.mem)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) (live : v.halted = false)
    (code : At P v.pc (updateProgram v.pc)) :
    ∀ j < updateTicks m a c, ∀ u ∈ (run P j v).support,
      Allowed W p q w m n v.mem c (indirect u.mem P[u.pc]?) := by
  obtain ⟨_, path, _⟩ := update_exact h old cand wide
  intro j hj u hu
  have lt : j < (updateLog p q B t a c).length := by rw [path.length]; exact hj
  rw [path.accesses P v rfl live code j lt u hu]
  exact update_allowed h cand a _ (List.getElem_mem lt)

#print axioms absent_charge
#print axioms update_allowed
#print axioms update_indirect_safe

end CVPRelease.ScoreFold
