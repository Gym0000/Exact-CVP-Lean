import ExactCVP.ReleaseDockCost

/-! # Deterministic execution at any live absolute placement -/

namespace CVPRelease.Dock

open CVP.Checks.AVW
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {H : Program} {s t z : State} {src base N w j k : ℕ} {A B C : HighBits.Edge N}

/-- ShiftBlock starts by clearing the running maximum. No incoming value
of 35, and no consistency assumption on the incoming peak, is required. -/
theorem first (here : Guest.Placed H s.pc (code s.pc)) :
    H[s.pc]? = some (.const 35 0) :=
  here 0 (by rw [code_length]; decide)

/-- A genuine first advance establishes the space invariant even for an
arbitrary initial peak. Its zero write can only reduce live storage. -/
theorem after_first (here : Guest.Placed H s.pc (code s.pc)) (live : s.halted = false)
    (pos : 0 < j) (hz : z ∈ (run H j s).support) :
    WellFormed z ∧ z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [Nat.add_comm j 1, run_add, run_one, step_const H s 35 0 live (first here),
      PMF.pure_bind] at hz
    have wf : WellFormed (constState s 35 0) := advance_wellFormed ..
    have peak : (constState s 35 0).peak ≤ max s.peak (space s.mem) := by
      change max s.peak (space (s.mem.update 35 0)) ≤ _
      rw [update_zero_eq_erase]
      exact max_le_max le_rfl (space_erase_le _ _)
    have time : s.time ≤ (constState s 35 0).time := Nat.le_add_right ..
    exact ⟨Verdict.run_wellFormed H j wf hz,
      (peak_le_initial_plus_twice_elapsed H j _ z wf hz).trans
        (Nat.add_le_add peak (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left time _)))⟩

/-- The actual count k is shared by the two physical stages, the placement
certificate, the write trace and the charged move. -/
structure Return (H : Program) (s t : State) (k src base w : ℕ)
    (A B C : HighBits.Edge N) : Prop where
  site : Guest.Placed H s.pc (code s.pc)
  start : s.halted = false
  trace : ∃ j u, k = j+18 ∧ Stages src base w A B C s.mem u t.mem j
  move : Adaptive.Move H (writes base N) (charge base N w s.pc) s t ⟨k, t.time-s.time⟩
  next : t.pc = s.pc + 262
  span : ∀ L, s.pc+262 ≤ L → Span (window base N w) L H s t k

/-- The count is selected at the shift breakpoint and only the 18 actual
instructions in the suffix are appended. No continuation fuel is spent. -/
theorem placed (a : Resident src base w A B C s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc)) :
    ∃ t k, Return H s t k src base w A B C := by
  obtain ⟨u,v,j,e⟩ := stages a
  obtain ⟨t,mem,pc,running,spans⟩ := e.full.steps s rfl
  subst v
  have atCode := here
  rw [code_eq] at atCode
  have span := spans H live atCode (s.pc+262) le_rfl
  have member : t ∈ (run H (j+18) s).support := by rw [span.run, PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H _ _ _ member
  have fuel : j+18 ≤ ticks N w := Nat.add_le_add_right e.count 18
  refine ⟨t,j+18,here,live,⟨j,u,rfl,e⟩,?_,pc,spans H live atCode⟩
  rw [charge_unit]
  exact ⟨⟨span.run, running live, (Nat.add_sub_of_le mono).symm,
    e.full.writes H s rfl live atCode⟩, fuel,
    (Nat.sub_le_iff_le_add'.mpr span.time).trans (Nat.mul_le_mul_left _ fuel)⟩

namespace Return

variable (r : Return H s t k src base w A B C)
include r

theorem path : Clear.Path H s t k (t.time-s.time) (writes base N) := r.move.path
theorem run_eq : run H k s = PMF.pure t := r.path.run_eq
theorem live : t.halted = false := r.path.live
theorem frame : SameOutside (writes base N) s.mem t.mem := r.path.frame
theorem count : k ≤ ticks N w := r.move.bound.1

theorem lower : 18 ≤ k := by
  obtain ⟨j,_,rfl,_⟩ := r.trace
  exact Nat.le_add_left ..

theorem well : WellFormed t :=
  (after_first r.site r.start ((by decide : 0 < 18).trans_le r.lower)
    (by rw [r.run_eq, PMF.mem_support_pure_iff] : t ∈ (run H k s).support)).1

theorem entry : Resident src base w A B C s.mem := by
  obtain ⟨_,_,_,e⟩ := r.trace
  exact e.start

theorem result : Ready src base w A B C t.mem := by
  obtain ⟨_,_,_,e⟩ := r.trace
  exact e.result

theorem exactRun : Edge.ExactRun (window base N w) text s.mem t.mem k (writes base N) := by
  obtain ⟨_,_,rfl,e⟩ := r.trace
  exact e.full

theorem written : PrefixIn text s.mem k (writes base N) := r.exactRun.writes

theorem reads : ShiftBlock.Reads (window base N w) H s k := by
  obtain ⟨_,_,rfl,e⟩ := r.trace
  exact e.reads H s rfl r.start (by rw [← code_eq]; exact r.site)

/-- The library postcondition can name the very state reached in this host. -/
theorem library : Runs (window base N w) text s.mem (ticks N w) (writes base N)
    (fun u => u = t.mem ∧ Ready src base w A B C u) :=
  ⟨t.mem,k,r.exactRun.steps,r.count,⟨rfl,r.result⟩,r.frame,r.written⟩

theorem time_le : t.time ≤ s.time + (charge base N w s.pc).time :=
  r.path.time.le.trans (Nat.add_le_add_left r.move.bound.2 _)

theorem resume (fuel : ℕ) : run H (k+fuel) s = run H fuel t := by
  rw [run_add, r.run_eq, PMF.pure_bind]

theorem resume_sub {fuel : ℕ} (enough : k ≤ fuel) :
    run H fuel s = run H (fuel-k) t := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, r.resume]

/-- Recover the precise shift exit, its physical certificate, and the sum
of the actual register instruction prices evaluated from that exit. -/
theorem split :
    ∃ j y, k = j+18 ∧
      ShiftBlock.Placed (window base N w) (s.pc+244) H s y j src base w A B C ∧
      Guest.Placed H y.pc (setupCode y.pc) ∧
      Clear.Path H y t 18 (Clear.blockCharge ops y.mem) setupWrites ∧
      t.pc = y.pc + 18 ∧ t.mem = evalBlock ops y.mem := by
  obtain ⟨j,u,rfl,e⟩ := r.trace
  have site := r.site
  unfold code at site
  have firstSite := Compile.placed_left site
  have lastSite := Compile.placed_right site
  rw [ShiftBlock.program_length] at lastSite
  obtain ⟨y, mem, pc, live, spans⟩ := e.shift.steps s rfl
  subst u
  rw [ShiftBlock.text_size] at pc
  have pre := e.shift.writes H s rfl r.start firstSite
  have span := spans H r.start firstSite (s.pc+244) le_rfl
  have shift : ShiftBlock.Placed (window base N w) (s.pc+244) H s y j src base w A B C :=
    ⟨e.count, pc, live r.start, span,
      span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e.count) _), e.shifted,
      e.shiftReads H s rfl r.start firstSite, pre, pre.frame⟩
  have pl : Guest.Placed H y.pc (setupCode y.pc) := by rw [pc]; exact lastSite
  have tail : run H 18 y = PMF.pure t := by
    have both := r.run_eq
    rw [run_add, span.run, PMF.pure_bind] at both
    exact both
  have ok := setup_ok (room e.start.low e.shifted.heightBound) (scalars e.shifted)
  have time := Clear.block_time ok.safe shift.live pl tail
  refine ⟨j,y,rfl,shift,pl,⟨tail,r.live,time,e.suffix.writes H y rfl shift.live pl⟩,?_,?_⟩
  · rw [pc, r.next, Nat.add_assoc]
  · obtain ⟨z, eq, _, _, tr⟩ := Steps.block ops ok.safe y rfl
    have other := (tr H shift.live pl _ le_rfl).run
    rw [ops_length, tail] at other
    have same : t = z := (PMF.mem_support_pure_iff ..).mp (by rw [← other]; simp)
    exact same.symm ▸ eq

end Return

#print axioms first
#print axioms after_first
#print axioms placed
#print axioms Return.path
#print axioms Return.well
#print axioms Return.library
#print axioms Return.split
#print axioms Return.resume

end CVPRelease.Dock
