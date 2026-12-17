import ExactCVP.ReleasePickScanVisit

/-! # The individual tests on the charged execution path -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Algorithm (run_add)
variable {m b H k j : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {P : Program} {entry z : State} {fuel ticks L : ℕ}

/-- Relative to the entry of a scan, the loads use offsets 13 and 15
and the sign test uses offset 18. The first load comes after eleven steps. -/
def Schedule (P : Program) (entry : State) (start pc : ℕ) (a : Fin m → Fraction)
    (d : Arrays) (b : ℕ) (p : Fraction) (cut : Fin (m+1)) : Prop :=
  ∀ r : Fin m, r.val < Pick.visits cut →
    Visit P entry (start+(11+17*r.val)) (pc+13) d r.val b p (a r) ∧
    11+17*r.val+5 < scanSteps cut

theorem Schedule.prepend {pc : ℕ} {cut : Fin (m+1)} (path : run P j entry = PMF.pure z)
    (h : Schedule P z 0 pc a d b p cut) : Schedule P entry j pc a d b p cut := by
  intro r hr
  obtain ⟨vis, bound⟩ := h r hr
  rw [Nat.zero_add] at vis
  exact ⟨vis.prepend path, bound⟩

theorem schedule (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p entry.mem) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered scan) entry.pc)) :
    Schedule P entry 0 entry.pc a d b p (Pick.scan xs b s) := by
  intro r hr
  unfold Pick.visits at hr
  obtain ⟨v, path, pc, alive, hv, c⟩ :=
    reach_guard l fit sep hx hs h live code (k := r.val) (by omega)
  have loopAt : At P v.pc (fragment ctl (.whilePos 21 (lowered body)) v.pc) := by
    rw [pc]
    exact code.second
  obtain ⟨head, _, atBody, _⟩ := loopAt.whileParts
  let y := testState 21 (v.pc+3) v
  have on : 0 < v.mem 21 := by rw [c.left]; omega
  have atY : y.pc = v.pc+3 := by simp [y, LinftySVP.Algorithm.Structured.testState_pc, on]
  have bodyAt : At P y.pc (fragment ctl (lowered body) y.pc) := atY.symm ▸ atBody
  obtain ⟨w, step, ⟨cw, pn, pd⟩, fr, _⟩ := exact_block rfl (address_run l hv r c)
  obtain ⟨z, mem, finish, awake, go⟩ := step y rfl
  have start : run P 1 v = PMF.pure y := LinftySVP.Layered.test_run alive head
  have move : run P 4 y = PMF.pure z := (go P rfl bodyAt.first _ le_rfl).run
  have reach : run P (0+(11+17*r.val)) entry = PMF.pure z := by
    rw [show 0+(11+17*r.val) = 6+17*r.val+(1+4) by omega, run_add, path, PMF.pure_bind,
      run_add, start, PMF.pure_bind, move]
  have pos : z.pc = entry.pc+13 := by
    rw [finish, atY, pc]
    rfl
  have vis := test_visit (hv.frame sep fr) sep r cw pn pd mem (awake rfl)
    (P := P) (finish ▸ bodyAt.second)
  rw [pos] at vis
  have obs := vis.prepend reach
  refine ⟨obs, ?_⟩
  unfold scanSteps
  split <;> omega

/-- The placement proof, precise time sum, prefix frame and ordered
reads describe the very same physical run. -/
theorem scan_trace (sep : Apart d m scanWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p entry.mem) (live : entry.halted = false) :
    let cut := Pick.scan xs b s
    ∃ z, (z.mem 20 = (cut.val : ℤ) ∧ z.mem 21 = 0 ∧ Input a d b p z.mem) ∧
      ∀ P, At P entry.pc (fragment ctl (lowered scan) entry.pc) →
        ∀ L, entry.pc+26 ≤ L →
          Execution (scanWindow a d b p) scan scanWrites P entry z
            (scanSteps cut) (scanTicks (Pick.visits cut)) L ∧
          Schedule P entry 0 entry.pc a d b p cut := by
  intro cut
  obtain ⟨z, k, result, go⟩ := scan_placed sep hx hs h live
  obtain ⟨_, path, _⟩ := scan_exact (tight ..) le_rfl sep hx hs h
  refine ⟨z, result, fun P code L lim => ?_⟩
  have e := go P code L lim
  rw [Attempt.steps_unique e.path path] at e
  exact ⟨e, schedule (tight ..) le_rfl sep hx hs h live code⟩

#print axioms schedule
#print axioms scan_trace

end CVPRelease.PickScan
