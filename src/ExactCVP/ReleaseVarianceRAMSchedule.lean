import ExactCVP.ReleaseVarianceRAMVisit

/-! # Ordered visits on the same path as the charged execution -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated uses)


variable {k H p left fuel L : ℕ} {W : Window}
  {x : Data k} {a : Bases} {m m₀ : Memory} {P : Program} {s z : State}

theorem loop_schedule (l : Layout W a k H p) (fit : x.fieldBits ≤ H)
    (le : left ≤ k) (h : Invariant x a H p m₀ left m) :
    ∃ u n, Steps W loop m u n ∧ Invariant x a H p m₀ 0 u ∧
      ∀ s : State, s.mem = m → s.halted = false → ∀ P,
        At P s.pc (fragment ctl (lowered loop) s.pc) →
        Schedule P (s.pc+45) s x a (k-left) n := by
  induction left generalizing m with
  | zero =>
    have off : ¬0 < m 210 := by rw [h.prog.counter]; simp
    have word : bits (m 210) ≤ (W.env 0).width := by
      rw [h.prog.counter]
      exact address_word (Nat.zero_le _)
    refine ⟨_, 3, Steps.whileDone (r := r[210]) off l.room word,
      h.transfer l.toSeparate, ?_⟩
    exact fun _ _ _ _ _ => ⟨fun _ => 0, fun i hi => (i.isLt.not_ge hi).elim,
      fun i _ hi => (i.isLt.not_ge hi).elim⟩
  | succ j ih =>
    let i : Fin k := ⟨k-(j+1), by omega⟩
    have idx : i.val = k-(j+1) := rfl
    obtain ⟨u, t, path, _, next, _⟩ := round_run l fit le h
    obtain ⟨f, n, tail, done, later⟩ := ih (by omega) (next.transfer l.toSeparate)
    have on : 0 < m 210 := by rw [h.prog.counter]; omega
    have word : bits (m 210) ≤ (W.env 0).width := by
      rw [h.prog.counter]
      exact address_word (le.trans l.cut)
    refine ⟨f, 1+t+2+n, Steps.whileMore (r := r[210]) on l.room word path tail, done, ?_⟩
    intro s hm live P code
    have atLoop : At P s.pc (fragment ctl (.whilePos 210 (lowered body)) s.pc) := code
    obtain ⟨head, _, atBody, edge⟩ := atLoop.whileParts
    let v := testState 210 (s.pc+3) s
    have pc : v.pc = s.pc+3 := by
      simp [v, LinftySVP.Algorithm.Structured.testState_pc, hm, on]
    have pos : At P v.pc (fragment ctl (lowered body) v.pc) := pc.symm ▸ atBody
    obtain ⟨b, event, bound⟩ := body_visit (s := v) (P := P) l h.input fit i (by omega) h.prog path hm rfl pos
    have first : run P 1 s = PMF.pure v := test_run live head
    have start := event.prepend first
    rw [pc, Nat.add_assoc] at start
    obtain ⟨z, hz, ret, awake, stepBody⟩ := path v hm
    have backAt : At P z.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [ret, pc]
      exact edge
    let back := LinftySVP.Algorithm.Structured.transfer ctl s.pc z
    have backMem : back.mem = u.update ctl 1 := by
      rw [LinftySVP.Algorithm.Structured.transfer_mem, hz]
    have backPC : back.pc = s.pc := transfer_pc ..
    have rest := later back backMem rfl P (backPC.symm ▸ code)
    rw [backPC, show k-j = i.val+1 by omega] at rest
    have toBack : run P (1+t+2) s = PMF.pure back := by
      rw [run_add, run_add, first, PMF.pure_bind, (stepBody P rfl pos _ le_rfl).run, PMF.pure_bind]
      exact run_transfer P ctl s.pc z (awake rfl) backAt
    exact rest.cons start (by omega) toBack

/-- The save starts at offset 48. The actual store instructions occur at
offsets 53 and 55, with duration of normalization allowed to vary by index. -/
theorem Execution.schedule (e : Execution W L P s z x a H p fuel)
    (l : Layout W a k H p) (fit : x.fieldBits ≤ H) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    Schedule P (s.pc+48) s x a 0 fuel := by
  have h := (e.preserved l.toSeparate 0 (Nat.zero_le _) s
    ((PMF.mem_support_pure_iff _ _).mpr rfl)).2.1
  obtain ⟨m, n, beginPath, _, init, _⟩ := init_run l h
  obtain ⟨u, t, path, last, all⟩ := loop_schedule l fit le_rfl init
  obtain ⟨_, j, endPath, _⟩ := reserve_run l.room l.word last.prog.small
    last.input.prec last.prog.peak last.input.cut
  have eq := Attempt.steps_unique e.path ((beginPath.seq path).seq endPath)
  obtain ⟨v, hv, pc, awake, exec⟩ := beginPath s rfl
  have rest := all v hv (awake live) P (pc ▸ code.first.second)
  have sched := rest.prepend (exec P live code.first.first _ le_rfl).run
  rw [pc, Nat.sub_self] at sched
  obtain ⟨clock, visits, order⟩ := sched
  exact ⟨clock, fun i hi => ⟨(visits i hi).1, (visits i hi).2.trans (by omega)⟩, order⟩

#print axioms loop_schedule
#print axioms Execution.schedule

end CVPRelease.VarianceRAM
