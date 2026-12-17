import ExactCVP.ReleaseCycleClose

/-! # A concrete charged implementation of the signed experiment -/
namespace CVPRelease.Cycle
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVPRelease.Flow
open scoped ENNReal

variable {H Z : Program} {pc h P N p F k base dst r tape : ℕ} {s t z : State}
    {T : ℕ → ℕ} {A B C : Edge N} {hN : 0 < N}

def layout (H Z : Program) (pc N h base dst tape p F : ℕ) (T : ℕ → ℕ) :=
  closed H Z (pc+82) N h (padSize N h) (Signed.precision h) base dst tape p F T

def cap (Z : Program) (pc N h base p F : ℕ) (T : ℕ → ℕ) :=
  let P := padSize N h
  let k := Signed.precision h
  let last := WalkFinish.budget h base P (finishPC (pc+82) Z.length)
  (budget (pc+82) h P k F p Z T last).trial (WalkInit.charge N h p F pc) (28*h)

def writes (dst tape p N h : ℕ) :=
  allowance dst p (padSize N h) (WalkFinish.writes ∪ WalkInit.writes tape N h) ∪ Repeat.scratch

theorem placed (hn : 0 < N) (A B C : Edge N) (calls : Signed.Calls Z T)
    (pl : Guest.Placed H s.pc (code s.pc Z)) (live : s.halted = false) (wf : WellFormed s)
    (args : WalkInit.Input s.mem (encode A B C) base dst tape p F)
    (room : VoteEnter.Layout N (padSize N (height (encode A B C))) base dst p F) :
    let h := height (encode A B C)
    let L := layout H Z s.pc N h base dst tape p F T
    ∃ μ, Adaptive.SignedRun Z T hn A B C (L.signed hn A B C) s (WalkInit.charge N h p F s.pc)
      (WalkInit.law H s N h) μ := by
  intro h L
  have first : At H s.pc (WalkInit.code s.pc) := Compile.placed_left
    (show Guest.Placed H s.pc (WalkInit.code s.pc ++ body (s.pc+82) Z) from pl)
  have rest := Compile.placed_right
    (show Guest.Placed H s.pc (WalkInit.code s.pc ++ body (s.pc+82) Z) from pl)
  rw [WalkInit.code_length] at rest
  have init : WalkInit.Accepts L s (encode A B C) tape p F := by
    apply WalkInit.accepts_of_post
    intro draw u pc data
    exact (show Head (s.pc+82) p F (Signed.precision h) u from
      ⟨pc,data.input.header,data.rounds,data.wire,data.input.bank,data.input.clean⟩)
  have cover : WalkInit.writes tape N h ⊆ L.writes ∪ Repeat.scratch := fun _ hi =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hi))
  obtain ⟨fit,hp,_⟩ := padSize_spec N h
  exact WalkInit.execute_signed hn A B C args live wf first cover init calls
    (connectors rest hn hp fit (height_spec _) room tape _ T)

/-- Every exit is returned on the same instruction clock and restores the
guest bank. In particular a mismatch cannot leave a stale coordinate. -/
structure End (Z : Program) (T : ℕ → ℕ) (s : State) (h base dst tape p F : ℕ)
    (y : Exit (Option (Coord N))) : Prop where
  next : y.state.pc = s.pc + (code s.pc Z).length
  live : y.state.halted = false
  well : WellFormed y.state
  clean : Guest.Clean F y.state.mem
  result : BlockABI.Result y.state.mem y.value
  observe : BlockABI.observe N y.state.mem = y.value
  abort : y.value = none → ∀ i, 250 ≤ i → i ≤ 253 → y.state.mem i = 0
  frame : SameOutside (writes dst tape p N h) s.mem y.state.mem
  ticks : y.ticks ≤ (cap Z s.pc N h base p F T).ticks
  time : y.state.time ≤ s.time + (cap Z s.pc N h base p F T).time
  peak : y.state.peak ≤ s.peak + 2*(y.state.time-s.time)

theorem endpoint {μ}
    (run : Adaptive.SignedRun Z T hN A B C
      ((layout H Z s.pc N (height (encode A B C)) base dst tape p F T).signed hN A B C)
      s (WalkInit.charge N (height (encode A B C)) p F s.pc)
      (WalkInit.law H s N (height (encode A B C))) μ)
    (y) (hy : y ∈ μ.support) :
    End Z T s (height (encode A B C)) base dst tape p F y := by
  have e := run.valid y hy
  have ret : Returned (s.pc+82) Z.length F y.state := e.rep.1
  have out : BlockABI.Result y.state.mem y.value := e.rep.2
  refine ⟨?_,e.live,e.well,ret.clean,out,e.read,?_,e.same,e.ticks,e.clock,e.elapsed⟩
  · rw [ret.next,code_length,finishPC,WalkFinish.length]
    omega
  · intro stop i lo hi
    rw [stop] at out
    have zero : y.state.mem 250 = 0 := out
    obtain ⟨u,v,w⟩ := ret.zero zero
    interval_cases i <;> assumption

/-- The oracle assumption is only the decision service, on legal requests.
The returned PMF keeps time, state, failures and the decoded coordinate. -/
theorem physical (hn : 0 < N) (A B C : Edge N) (calls : Signed.Calls Z T)
    (pl : Guest.Placed H s.pc (code s.pc Z)) (live : s.halted = false) (wf : WellFormed s)
    (args : WalkInit.Input s.mem (encode A B C) base dst tape p F)
    (room : VoteEnter.Layout N (padSize N (height (encode A B C))) base dst p F) :
    let h := height (encode A B C)
    let cost := cap Z s.pc N h base p F T
    let best := decode hn (minimum (encode A B C) 0)
    ∃ μ : PMF (Exit (Option (Coord N))),
      Segment H s cost.ticks μ ∧ μ.map Exit.value = Signed.law Z T hn A B C ∧
      μ.map (fun y => BlockABI.observe N y.state.mem) = Signed.law Z T hn A B C ∧
      (∀ y ∈ μ.support, End Z T s h base dst tape p F y) ∧
      Walk.First A B C best ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | End Z T s h base dst tape p F y ∧
        BlockABI.observe N y.state.mem = some best} ∧
      ∀ b ≥ cost.ticks, run H b s = μ.bind (fun y => run H (b-y.ticks) y.state) := by
  intro h cost best
  obtain ⟨μ,sim⟩ := placed hn A B C calls pl live wf args room
  obtain ⟨first,hit⟩ := Adaptive.signed_hit calls sim
  refine ⟨μ,sim.physical,sim.marginal,sim.readLaw,endpoint sim,first,hit.trans ?_,sim.resume⟩
  exact μ.toOuterMeasure_mono fun y hy => ⟨endpoint sim y hy.2,hy.1.2⟩

#print axioms code
#print axioms placed
#print axioms endpoint
#print axioms physical
end CVPRelease.Cycle
