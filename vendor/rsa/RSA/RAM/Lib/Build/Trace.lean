module

public import RSA.RAM.Lib.Frame
public import RSA.Machine.Primitives.Literal
public import LinftySVP.Algorithm.SpaceFromTime

/-! Composition of deterministic executions with their actual prefix write sets. -/

public section

namespace RSA.RAM.Lib.Build

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered (test_run)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

structure Trace (w : Window) (E : Finset ℕ) (t : Text) (m u : Memory) (k : ℕ) : Prop where
  steps : Steps w t m u k
  frame : SameOutside E m u
  writes : PrefixIn t m k E

namespace Trace

theorem first {P : Program} {s : State} {i : Instr} {E : Finset ℕ}
    (fetch : P[s.pc]? = some i) (write : ∀ a, writeTarget s.mem i = some a → a ∈ E) :
    WritePrefix P s 1 E := by
  intro j hj v hv _ op hop a ha
  have : j = 0 := by omega
  subst j
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
  exact write a ((Option.some.inj (hop.symm.trans fetch)) ▸ ha)

theorem append {P : Program} {s u : State} {k l : ℕ} {E : Finset ℕ}
    (runK : run P k s = PMF.pure u) (hk : WritePrefix P s k E)
    (hl : WritePrefix P u l E) : WritePrefix P s (k+l) E := by
  intro i hi v hv live op hop a ha
  by_cases early : i < k
  · exact hk i early v hv live op hop a ha
  · rw [show i = k+(i-k) by omega, run_add, runK, PMF.pure_bind] at hv
    exact hl (i-k) (by omega) v hv live op hop a ha

theorem edge {P : Program} {s : State} {target : ℕ} {E : Finset ℕ}
    (live : s.halted = false) (code : At P s.pc [.const ctl 1, .jmpPos ctl target])
    (ctrl : ctl ∈ E) : WritePrefix P s 2 E := by
  have head : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using code 1 (by simp)
  exact append ((run_one P s).trans (step_const P s ctl 1 live head))
    (first head (by simpa [writeTarget] using ctrl)) (first next (by simp [writeTarget]))

theorem atom {w : Window} {E : Finset ℕ} {m : Memory} (op : Named.Op (Fin 256))
    (det : ∀ d, op.lower bank 0 ≠ .fairBit d) (safe : safeOp w m (op.lower bank 0))
    (written : (op.lower bank 0).writeAddress m ∈ E) :
    Trace w E (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  refine ⟨Steps.atom op det safe, ?_, ?_⟩
  · intro a ha
    exact (op.lower bank 0).eval_preserves m false a (fun eq => ha (eq ▸ written))
  · rintro P s rfl _ placed
    have fetch : P[s.pc]? = some (op.lower bank 0).instruction := by
      simpa [fragment, locations, Event.instruction, Named.Stmt.lower] using
        placed 0 (by simp [fragment, locations, Named.Stmt.lower])
    apply first fetch
    generalize op.lower bank 0 = o at written ⊢
    cases o <;> simp_all [Op.instruction, Op.writeAddress, writeTarget]

theorem skip (w : Window) (E : Finset ℕ) (m : Memory) : Trace w E .skip m m 0 :=
  ⟨Steps.skip w m, SameOutside.refl _ _, fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem mono {w E F t m u k} (h : Trace w E t m u k) (incl : E ⊆ F) :
    Trace w F t m u k :=
  ⟨h.steps, h.frame.mono incl, fun P s hm live place j hj v hv hl i hi a ha =>
    incl (h.writes P s hm live place j hj v hv hl i hi a ha)⟩

theorem seq {w E a b m u v k l} (h : Trace w E a m u k) (g : Trace w E b u v l) :
    Trace w E (.seq a b) m v (k+l) := by
  refine ⟨h.steps.seq g.steps, h.frame.trans g.frame, ?_⟩
  intro P s hm live placed
  obtain ⟨x, hx, pc, running, body⟩ := h.steps s hm
  have next : At P x.pc (fragment ctl (lowered b) x.pc) := pc ▸ placed.second
  exact append (body P live placed.first _ le_rfl).run
    (h.writes P s hm live placed.first) (g.writes P x hx (running live) next)

theorem ifPos {w E r a b m u k} (on : 0 < m r.val)
    (reg : ctl < w.hi) (word : bits (m r.val) ≤ (w.env 0).width)
    (h : Trace w E a m u k) : Trace w E (.ifPos r a b) m u (1+k) := by
  refine ⟨Steps.ifTrue on reg word h.steps, h.frame, ?_⟩
  intro P s hm live placed
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+(lowered b).size+3 := by simp [x, testState_pc, hm, on]
  exact append (test_run live head) (first head (by simp [writeTarget]))
    (h.writes P x hm rfl (pc ▸ branch))

theorem ifNonpos {w E r a b m u k} (off : ¬ 0 < m r.val)
    (reg : ctl < w.hi) (word : bits (m r.val) ≤ (w.env 0).width)
    (ctrl : ctl ∈ E) (h : Trace w E b m u k) :
    Trace w E (.ifPos r a b) m (u.update ctl 1) (1+k+2) := by
  refine ⟨Steps.ifFalse off reg word h.steps, h.frame.update ctrl 1, ?_⟩
  intro P s hm live placed
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have here : At P x.pc (fragment ctl (lowered b) x.pc) := pc ▸ branch
  obtain ⟨y, _, py, ly, body⟩ := h.steps x hm
  have code : At P y.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered b).size+3+(lowered a).size)] :=
    by simpa only [py,pc] using back
  exact append (by rw [run_add, test_run live head, PMF.pure_bind]
                   exact (body P rfl here _ le_rfl).run)
    (append (test_run live head) (first head (by simp [writeTarget])) (h.writes P x hm rfl here))
    (edge (ly rfl) code ctrl)

end Trace
end RSA.RAM.Lib.Build
