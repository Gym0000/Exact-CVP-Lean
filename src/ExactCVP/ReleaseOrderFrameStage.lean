import ExactCVP.ReleaseOrderFrameRead

/-!
# Stopped-law composition

When the two order engines supply paid stages, the result retains their
joint law as a readout of final physical memory. A uniform cap is used only
to budget all exits together. The pointwise result uses the actual frontier.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spec (Coeff)
open FlagImage (Stage)

abbrev Answer (n : ℕ) := Option (Coeff n)

/-- An order stage must reach the appropriate continuation with its link,
a clean frontier and the completed output on every supported exit. -/
structure AtReturn (H : Program) (q : Pass) (p cap w : ℕ) (a : State)
    {n : ℕ} (x : Answer n) (b : State) : Prop where
  live : b.halted = false
  site : Guest.Placed H b.pc (image (returnOps q))
  result : ∃ f ≤ cap, Completed p f w a.mem b.mem x

/-- Evidence available to the second order engine, including the first
descriptor, its protected prefix and the resumed caller ports. -/
structure FirstLeg (H : Program) (F f w k : ℕ) (s a b c : State)
    {n : ℕ} (x : Answer n) : Prop where
  start : Execution H startOps s.mem (free F) (startWrites F) s a
  ready : Ready F (free F) s.mem a.mem
  first : b ∈ (run H k a).support
  done : Completed (free F) f w a.mem b.mem x
  between : Execution H (returnOps .first) s.mem f (returnWrites .first F) b c
  post : Published .first F f s.mem b.mem c.mem

/-- The final postcondition retains the actual path, including both calls. -/
def Result (H : Program) (F cap w v : ℕ) (s : State) {n : ℕ}
    (xy : Answer n × Answer n) (t : State) : Prop :=
  ∃ a b c d f g k l, Journey H F f g w v k l s a b c d t xy.1 xy.2 ∧ g ≤ cap ∧
    Delivered F g (max w v) s.mem b.mem d.mem t.mem xy.1 xy.2

variable {H : Program} {s a b c d t : State} {F f g w v k n cap B C : ℕ}
  {x y : Answer n} {Q : Answer n → PMF (Answer n)} {P : PMF (Answer n)}

theorem AtReturn.of_output {r pc : ℕ} {D : GroupGate.Data r n} {budget : GroupEngine.Budget}
    {q : Pass} (h : GroupEngine.Output D a pc budget x b)
    (link : b.mem 257 = a.mem 257) (pl : Guest.Placed H pc (image (returnOps q)))
    (limit : D.p+budget.growth ≤ cap) : AtReturn H q D.p cap budget.width a x b := by
  obtain ⟨f, done, le⟩ := OrderFrame.of_output h link
  exact ⟨h.live, h.dest.symm ▸ pl, f, le.trans limit, done⟩

theorem Execution.budget {os : Ops} {m : Memory} {E : Finset ℕ}
    (e : Execution H os m f E s t) (le : f ≤ cap) :
    FlagImage.Local H s t (fee os.length (savedBits m) (addressBits cap)) := by
  have bd := fee_mono os.length (savedBits m) le
  obtain ⟨j, hj, path⟩ := e.physical.run
  exact ⟨⟨j, hj.trans bd, path⟩, e.paid.trans (Nat.add_le_add_left bd _), e.path.live⟩

/-- The second stage is permitted to depend on the first value. -/
def Second (H : Program) (F cap w v C : ℕ) (s : State)
    (Q : Answer n → PMF (Answer n)) : Prop :=
  ∀ {a b c f k x}, FirstLeg H F f w k s a b c x → f ≤ cap →
    ∃ ν, Stage H c C (Q x) (fun y d =>
      AtReturn H .second f cap v c y d ∧ Compatible F b.mem d.mem x y) ν

theorem after_first (leg : FirstLeg H F f w k s a b c x) (limit : f ≤ cap)
    (second : Second H F cap w v C s Q) :
    let price := fee 49 (savedBits s.mem) (addressBits cap)
    ∃ ν, Stage H b (price + (C+price)) ((Q x).map (Prod.mk x)) (Result H F cap w v s) ν := by
  intro price
  obtain ⟨ν, stage⟩ := second leg limit
  have endAt : ∃ μ, Stage H c (C+price) ((Q x).map (Prod.mk x)) (Result H F cap w v s) μ := by
    refine stage.next (Prod.mk x) ?_
    rintro z hz ⟨out, ok⟩
    obtain ⟨g, hi, done⟩ := out.result
    obtain ⟨t, finish, post, _⟩ := finish_placed leg.post.ready done out.live out.site
    have path : Journey H F f g w v k z.ticks s a b c z.state t x z.value :=
      ⟨leg.start, leg.first, leg.between, stage.segment.physical z hz, finish,
        leg.ready, leg.done, leg.post, done, post⟩
    exact ⟨t, finish.budget hi, a, b, c, z.state, f, g, k, z.ticks, path, hi, path.deliver ok⟩
  obtain ⟨_, stage'⟩ := endAt
  exact stage'.before (leg.between.budget limit)

/-- A fixed host with two supplied order stages. No independence of the
second value or common stopping time of the branches is required. -/
theorem execute (entry : Entry F s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc startCode)
    (first : ∀ a, Execution H startOps s.mem (free F) (startWrites F) s a →
      Ready F (free F) s.mem a.mem →
      ∃ μ, Stage H a B P (AtReturn H .first (free F) cap w a) μ)
    (second : Second H F cap w v C s Q) :
    let price := fee 49 (savedBits s.mem) (addressBits cap)
    let total := fee 44 (savedBits s.mem) (addressBits (free F)) + (B + (price + (C+price)))
    let law := P.bind fun x => (Q x).map (Prod.mk x)
    ∃ ν, Stage H s total law (Result H F cap w v s) ν ∧
      ν.map (fun z => readPair n z.state.mem) = law := by
  intro price total law
  obtain ⟨a, start, ready, _⟩ := start_placed entry live site
  obtain ⟨_, stage⟩ := first a start ready
  have body : ∃ μ, Stage H a (B+(price+(C+price))) law (Result H F cap w v s) μ := by
    refine stage.follow (fun x => (Q x).map (Prod.mk x)) ?_
    intro z hz out
    obtain ⟨f, hi, done⟩ := out.result
    obtain ⟨c, between, post, _⟩ := between_placed ready done out.live out.site
    exact after_first (k := z.ticks) (a := a) (c := c)
      ⟨start, ready, stage.segment.physical z hz, done, between, post⟩ hi second
  obtain ⟨_, after⟩ := body
  obtain ⟨ν, all⟩ := after.before start.physical
  refine ⟨ν, all, ?_⟩
  rw [← all.law, PMF.map, PMF.map]
  refine Flow.bind_on fun z hz => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, out⟩ := (all.post z hz).1
  exact congrArg PMF.pure out.read

#print axioms AtReturn.of_output
#print axioms Execution.budget
#print axioms after_first
#print axioms execute

end CVPRelease.OrderFrame
