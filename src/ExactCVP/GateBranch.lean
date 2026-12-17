import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

private theorem gate_first_write {P : Program} {s : State} {i : Instr} {E : Finset ℕ}
    (fetch : P[s.pc]? = some i) (ok : ∀ a, writeTarget s.mem i = some a → a ∈ E) :
    WritePrefix P s 1 E := by
  intro j hj u hu _ op hop a ha
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  have same : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  subst u
  exact ok a ((Option.some.inj (hop.symm.trans fetch)) ▸ ha)

private theorem gate_transfer_write {P : Program} {s : State} {target : ℕ} {E : Finset ℕ}
    (live : s.halted = false) (code : At P s.pc [.const ctl 1, .jmpPos ctl target])
    (ctrl : ctl ∈ E) : WritePrefix P s 2 E := by
  have head : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using code 1 (by simp)
  exact writePrefix_append ((run_one P s).trans (step_const P s ctl 1 live head))
    (gate_first_write head (by simpa [writeTarget] using ctrl))
    (gate_first_write next (by simp [writeTarget]))

/-- Taking the positive branch adds one test and preserves the body's exact postcondition. -/
theorem gate_ifPos_run {w : Window} {r : Fin 256} {yes no : Text} {m : Memory}
    {ticks : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (room : ctl < w.hi) (on : 0 < m r.val) (wide : bits (m r.val) ≤ (w.env 0).width)
    (body : Runs w yes m ticks E post) :
    Runs w (.ifPos r yes no) m (1+ticks) E post := by
  obtain ⟨u, k, steps, bound, value, frame, writes⟩ := body
  refine ⟨u, 1+k, Steps.ifTrue on room wide steps, Nat.add_le_add_left bound 1,
    value, frame, ?_⟩
  intro P s hm live placed
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
  rw [bank_address_zero] at head
  let x := testState r.val (s.pc+(lowered no).size+3) s
  have pc : x.pc = s.pc+(lowered no).size+3 := by simp [x, testState_pc, hm, on]
  exact writePrefix_append (test_run live head) (gate_first_write head (by simp [writeTarget]))
    (writes P x hm rfl (pc ▸ branch))

/-- The nonpositive branch ends with the two instructions of the control transfer. -/
theorem gate_ifNonpos_run {w : Window} {r : Fin 256} {yes no : Text} {m : Memory}
    {ticks : ℕ} {E : Finset ℕ} {post next : Memory → Prop}
    (room : ctl < w.hi) (off : ¬ 0 < m r.val) (wide : bits (m r.val) ≤ (w.env 0).width)
    (ctrl : ctl ∈ E) (body : Runs w no m ticks E post)
    (finish : ∀ u, SameOutside E m u → post u → next (u.update ctl 1)) :
    Runs w (.ifPos r yes no) m (1+ticks+2) E next := by
  obtain ⟨u, k, steps, bound, value, frame, writes⟩ := body
  refine ⟨u.update ctl 1, 1+k+2, Steps.ifFalse off room wide steps, by omega,
    finish u frame value, frame.update ctrl 1, ?_⟩
  intro P s hm live placed
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts placed
  rw [bank_address_zero] at head
  let x := testState r.val (s.pc+(lowered no).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have here : At P x.pc (fragment ctl (lowered no) x.pc) := pc ▸ branch
  obtain ⟨y, _, py, ly, path⟩ := steps x hm
  have code : At P y.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered no).size+3+(lowered yes).size)] :=
    by simpa only [py, pc] using back
  have route : run P (1+k) s = PMF.pure y := by
    rw [run_add, test_run live head, PMF.pure_bind]
    exact (path P rfl here _ le_rfl).run
  exact writePrefix_append route
    (writePrefix_append (test_run live head) (gate_first_write head (by simp [writeTarget]))
      (writes P x hm rfl here)) (gate_transfer_write (ly rfl) code ctrl)

/-- Skipping a guarded body writes only the control word, even transiently. -/
theorem gate_skip_run {w : Window} {r : Fin 256} {body : Text} {m : Memory}
    (room : ctl < w.hi) (off : ¬ 0 < m r.val) (wide : bits (m r.val) ≤ (w.env 0).width) :
    Runs w (.ifPos r body .skip) m 3 {ctl} (fun u => u = m.update ctl 1) := by
  exact gate_ifNonpos_run room off wide (Finset.mem_singleton_self _)
    (Runs.skip w m {ctl} (post := fun s => s = m) rfl) (fun u _ hu => by rw [hu])

end Pilot.B
