import ExactCVP.ReleaseReverseRAMVisit

/-! # Real visits through the forward branch and the back edge -/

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

/-- Factor one body at the two call boundaries. -/
theorem body_visit (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (i : Fin k) (h : Invariant x a (i.val+1) m) :
    ∃ u fuel, Steps W body m u fuel ∧ Invariant x a i.val u ∧
      ∀ (s : State), s.mem = m → s.halted = false → ∀ P,
        At P s.pc (fragment ctl (lowered body) s.pc) →
        ∃ j l, Visit W P (s.pc+13) s x a H Y i j l ∧ j+l ≤ fuel := by
  obtain ⟨v, j, prep, _, ⟨regs, ready⟩, fp, _⟩ := prepare_ready b g i h
  obtain ⟨z, l, call, cap, ⟨sample, small⟩, fc, pre⟩ := CenterRAM.program_call ready
  have rz := regs.frame (u := z) fun j lo hi => CenterRAM.call_preserved fc j lo (by omega)
  obtain ⟨u, t, finish, _, ⟨next, value⟩, ff, _⟩ := finish_run b x.hk i rz small
  have sub : CenterRAM.callWrites ⊆ bankWrites := Finset.subset_union_left
  have frame : SameOutside (oneWrites (a.vec+i.val)) m u :=
    (fp.union_trans (fc.union_trans ff)).mono
      (Finset.union_subset (prep_subset.trans Finset.subset_union_left)
        (Finset.union_subset (sub.trans Finset.subset_union_left) (finish_subset _)))
  refine ⟨u, j+(l+t), prep.seq (call.seq finish),
    h.advance b.toSeparate i frame next (value.trans sample.value), ?_⟩
  intro s hm live P code
  obtain ⟨v', hv, pc, running, first⟩ := prep s hm
  have atCall : At P v'.pc (fragment ctl (lowered CenterRAM.callText) v'.pc) :=
    pc ▸ code.second.first
  have read := (first P live code.first _ le_rfl).run
  obtain ⟨z', hz, ret, awake, second⟩ := call v' hv
  have lim := CenterRAM.placement_limit atCall (by rw [CenterRAM.call_size]; decide)
  have span := second P (running live) atCall P.length lim
  subst v
  subst z
  rw [CenterRAM.call_size] at ret
  exact ⟨j, l, ⟨v', z', read, pc, atCall, running live, regs, ready, call, span, pre, fc, cap,
    ret, awake (running live), sample, small⟩, by omega⟩

/-- Reconstruct all the visits within a single returning loop path.
The incoming state can be at any loop guard, including the exit. -/
theorem loop_schedule (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (le : left ≤ k) (h : Invariant x a left m) :
    ∃ u fuel, Steps W loop m u fuel ∧ ∀ s : State, s.mem = m → s.halted = false → ∀ P,
      At P s.pc (fragment ctl (lowered loop) s.pc) →
      Schedule W P (s.pc+16) s x a H Y left fuel := by
  induction left generalizing m with
  | zero =>
    have off : ¬0 < m 251 := by rw [h.regs.count]; simp
    have word : bits (m 251) ≤ (W.env 0).width := by rw [h.regs.count]; exact address_word (Nat.zero_le _)
    refine ⟨_, 3, Steps.whileDone (r := r[251]) off b.room word, ?_⟩
    exact fun _ _ _ _ _ => ⟨fun _ => 0, fun _ => 0, fun i hi => (Nat.not_lt_zero _ hi).elim,
      fun _ j _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ l ih =>
    let i : Fin k := ⟨l, le⟩
    obtain ⟨u, t, path, next, visit⟩ := body_visit b g i h
    obtain ⟨f, n, tail, later⟩ := ih (Nat.le_of_succ_le le) (next.transfer b.toSeparate)
    have on : 0 < m 251 := by rw [h.regs.count]; omega
    have word : bits (m 251) ≤ (W.env 0).width := by
      rw [h.regs.count]
      exact address_word (le.trans b.count)
    refine ⟨f, 1+t+2+n, Steps.whileMore (r := r[251]) on b.room word path tail, ?_⟩
    intro s hm live P code
    have atLoop : At P s.pc (fragment ctl (.whilePos 251 (lowered body)) s.pc) := code
    obtain ⟨head, _, atBody, edge⟩ := atLoop.whileParts
    let v := testState 251 (s.pc+3) s
    have pc : v.pc = s.pc+3 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, hm, on]
    have pos : At P v.pc (fragment ctl (lowered body) v.pc) := pc.symm ▸ atBody
    obtain ⟨j, len, here, bound⟩ := visit v hm rfl P pos
    have first : run P 1 s = PMF.pure v := test_run live head
    have start := here.prepend first
    rw [pc, Nat.add_assoc] at start
    obtain ⟨z, hz, ret, awake, stepBody⟩ := path v hm
    have backAt : At P z.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [ret, pc]
      exact edge
    let back := transfer ctl s.pc z
    have backMem : back.mem = u.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, hz]
    have backPC : back.pc = s.pc := transfer_pc ..
    have rest := later back backMem rfl P (backPC.symm ▸ code)
    rw [backPC] at rest
    have toBack : run P (1+t+2) s = PMF.pure back := by
      rw [run_add, run_add, first, PMF.pure_bind, (stepBody P rfl pos _ le_rfl).run, PMF.pure_bind]
      exact run_transfer P ctl s.pc z (awake rfl) backAt
    exact rest.cons i start (by omega) toBack

theorem text_schedule (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (h : Input x a s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ u fuel, Steps W text s.mem u fuel ∧ Schedule W P (s.pc+27) s x a H Y k fuel := by
  obtain ⟨v, n, clear, _, init, _⟩ := initialize_run b h
  obtain ⟨u, t, path, all⟩ := loop_schedule b g le_rfl init
  obtain ⟨y, hy, pc, awake, first⟩ := clear s rfl
  have rest := all y hy (awake live) P (pc ▸ code.second)
  rw [pc] at rest
  exact ⟨u, n+t, clear.seq path, rest.prepend (first P live code.first _ le_rfl).run⟩

/-- No run of the placed text can return early and later be counted
again as a return. The two fuel witnesses therefore coincide. -/
theorem LocalPrefix.no_early {j cells bits' : ℕ}
    (data : LocalPrefix P s.pc s fuel cells bits') (read : run P j s = PMF.pure z)
    (pc : z.pc = s.pc+383) : fuel ≤ j := by
  by_contra! lt
  have mem : z ∈ (run P j s).support := by rw [read]; exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨_, pos, _, eq, lim, _⟩ := data j lt z mem
  omega

/-- The intervals refer to the very same run as the cost and frame.
The entry to the combined call is at offset 27 on every iteration. -/
theorem Execution.schedule {L : ℕ} (e : Execution W L P s z x a H Y fuel)
    (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (h : Input x a s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    Schedule W P (s.pc+27) s x a H Y k fuel := by
  obtain ⟨u, t, path, schedule⟩ := text_schedule b g h live code
  obtain ⟨v, _, pc, _, actual⟩ := path s rfl
  rw [text_size] at pc
  have le := e.data.no_early (actual P live code _ le_rfl).run pc
  have ge := (local_prefix path live code).no_early e.span.run e.pc
  exact Nat.le_antisymm le ge ▸ schedule

#print axioms Execution.schedule
#print axioms body_visit
#print axioms loop_schedule
#print axioms text_schedule

end CVPRelease.ReverseRAM
