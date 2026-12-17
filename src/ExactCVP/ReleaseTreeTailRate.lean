import ExactCVP.ReleaseFreshRun
import ExactCVP.ReleaseTreeAppend
import ExactCVP.ReleaseTreeHead
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseFreshSingle
import ExactCVP.ReleaseTreeTailRateExample

/-!
# Uniform post-head tree and repeated forest costs

* `width_le` and `budget_le` use `TailInputs` at the caller's PC.
  The explicit width is 24 b² + 144 b + 488. The tail unit is
  `TreeAppend.factor` times its twenty-first power.
* `scalar_bounds` covers every key at every index of the three maxima.
  `UniformHead` supplies just the actual preparation and leaf bounds.
  `uniform_of_estimates` connects estimates stated in terms of individual
  addresses and input scalars. Its premises never require a layout at f.
* `last_le` prices the growth from the base, including the initial array.
  `allocation_le` gives a cap in terms of the scalar alone. Its binary
  size has rate zero by `spaceCap_size_rate`.
* `cost_le_charge` keeps the one-time and per-head charges separate.
  `cost_le`, `unit_rate` and `cost_rate` use just one common bound.
  `cost_le_separate` and `cost_rate_separate` allow different allowances.
* `placed_tail` and `release` give live executions on the fixed images.
  The old heap is arbitrary outside the input words and shared arrays.
  `forest` specializes the result to the concrete nonempty reader.

Build the ReleaseTreeTailRate suffixes Width, Growth, Max, Cost, Rates,
Bridge, Placed, Visit, Forest, Boundary and Example in order, then this file.
-/

namespace CVPRelease.TreeTailRate

open ForestLoop (Batch cursor)
open FreshForest (Ports Shared reserve args job edge tailPrice bound)
open EndLeaf (Request)
open LinftySVP.Algorithm (State Program run space)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open FlagImage (Stage)
open GDD.Prob (iidList)

variable {D c b H L pc : ℕ} {mode : Bool} {p : Ports}
    {x : ForestArgs.Args} {q : Request x.d x.tail D c} {P : Program} {s : State}

theorem R_eq (b : ℕ) : R b = 24*b^2 + 144*b + 488 := by
  rw [R,cells,Nat.pow_eq]
  ring

/-- From raw argument bounds to the repeated price, with no execution
hypotheses. The same explicit polynomial works at hypothetical indices
outside every physically valid layout. -/
theorem scalar_bounds (h : Inputs x q pc b)
    (head : UniformHead mode (Batch.fromArgs x) q p (pc+87+2) H L) :
    let t := Batch.fromArgs x
    let B := inputCap b
    let w := 2*B+L
    let site := pc+87+2
    reserve t q ≤ (t.k+t.cap+1)*reserveUnit B ∧
    t.last (reserve t q) ≤ x.f + advance t.count t.k t.cap B ∧
    t.last (reserve t q) < x.f + spaceCap B ∧
    (∀ f used left, InBox t q f used left →
      let a := args t p f used left
      (∀ M, TreeAppend.width (job mode t a q site M) (edge t a) ≤ R w ∧
        TreeAppend.budget (job mode t a q site M) (edge t a) ≤ (t.k+t.cap+1)*poly w) ∧
      tailPrice mode t q a site ≤ (t.k+t.cap+1)*poly w) ∧
    bound mode t q p site ≤ H + (t.k+t.cap+1)*poly w ∧
    FreshForest.cost mode x p q pc ≤ charge t.count t.k t.cap B H L ∧
    FreshForest.cost mode x p q pc ≤ volume t.count t.k t.cap * (2 * fullUnit B H L) := by
  intro t B w site
  have bat := h.batch
  refine ⟨reserve_le bat.toShape,h.growth,(allocation_le bat).2.2,?_,bound_le bat head,
    cost_le_charge bat h.scale_le (h.site.trans (le_inputCap b)) head,cost_le_separate h head⟩
  intro f used left box a
  have leaf := (head _ box.1 _ box.2.1 _ box.2.2).leaf
  refine ⟨?_,tailPrice_le_of_box bat box leaf⟩
  intro M
  have key := job_inputs (counters_of_box bat box p L) (leaf.mono (Nat.le_add_left ..)) M
  exact ⟨width_le key,budget_le key⟩

/-- Arbitrary live placement and continuation. The installed arithmetic
prefix uses its original window. On every return, the unallocated suffix
has its old contents, the list can be read back, and the scalar price
pays for both the stopped fuel and the charged RAM clock. -/
theorem release (h : Inputs x q s.pc b)
    (head : UniformHead mode (Batch.fromArgs x) q p (s.pc+87+2) b b)
    (valid : x.Valid) (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (src : Shared mode (Batch.fromArgs x) p q s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (FreshForest.program mode s.pc)) :
    let t := Batch.fromArgs x
    let endAt := s.pc + (FreshForest.program mode s.pc).length
    let price := volume x.reps x.arrivals x.cap * unit b
    let answer := (iidList (FreshForest.law t q) x.reps).map List.flatten
    FreshForest.cost mode x p q s.pc ≤ price ∧
    Runs (ForestArgs.window x) ForestArgs.text s.mem (ForestArgs.ticks x)
      ForestArgs.writes (ForestArgs.Live x) ∧
    PrefixIn ForestArgs.text s.mem (ForestArgs.ticks x) ForestArgs.writes ∧
    ∃ μ, Stage P s price answer (Running t s.mem (reserve t q) endAt 0) μ ∧
      μ.map (fun y => AppendRoots.readback t.n y.state.mem) = answer ∧
      (∀ N ≥ price, run P N s = μ.bind fun y => run P (N-y.ticks) y.state) ∧
      ∀ y ∈ μ.support, y.state ∈ (run P y.ticks s).support ∧
        y.ticks ≤ price ∧ y.state.time ≤ s.time+price ∧
        max y.state.peak (space y.state.mem) ≤ max s.peak (space s.mem) + 2*price ∧
        SameOutside (footprint x.f (cursor y.state)) s.mem y.state.mem ∧
        cursor y.state ≤ x.f + advance x.reps x.arrivals x.cap (inputCap b) ∧
        AppendRoots.readback t.n y.state.mem = y.value := by
  intro t endAt price answer
  have paid := cost_le h head
  obtain ⟨setup,pre,μ,stage,read⟩ := placed_forest valid high input src live site
  have full := SearchFork.weaken stage paid
  refine ⟨paid,setup,pre,μ,full,read,full.segment.resume,?_⟩
  intro y hy
  obtain ⟨out,time⟩ := full.post y hy
  have path := full.segment.physical y hy
  refine ⟨path,full.segment.bounded y hy,time,?_,out.frame_out,out.upper.trans h.growth,
    out.control.read⟩
  have pay : y.state.time ≤ s.time+price := time
  have grow := TapeRAM.run_growth path
  change TapeRAM.baseline y.state ≤ TapeRAM.baseline s + 2*price
  omega

/-- The nonempty child table supplies the reader of the mathematical
forest. Its distribution is observed in the actual concatenation array. -/
theorem forest (A : Spec.Basis D (15*x.d+x.tail)) (target : Fin D → ℚ) (Q : ℚ)
    (xs : List (Spec.Coeff (15*x.d+x.tail-(Projector.step A Q x.n).cut.val)))
    (pos : 0 < xs.length) (idx : x.i = (Projector.step A Q x.n).index)
    (h : Inputs x (FreshForest.reader x A target Q xs pos) s.pc b)
    (head : UniformHead mode (Batch.fromArgs x) (FreshForest.reader x A target Q xs pos)
      p (s.pc+87+2) b b)
    (valid : x.Valid) (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (src : Shared mode (Batch.fromArgs x) p (FreshForest.reader x A target Q xs pos) s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (FreshForest.program mode s.pc)) :
    let t := Batch.fromArgs x
    let u := FreshForest.reader x A target Q xs pos
    let answer := Forest.forest A target Q RecPlan.fair x.n x.a x.reps xs
    let price := volume x.reps x.arrivals x.cap * unit b
    ∃ μ, Stage P s price answer
        (Running t s.mem (reserve t u) (s.pc+(FreshForest.program mode s.pc).length) 0) μ ∧
      μ.map (fun e => AppendRoots.readback t.n e.state.mem) = answer := by
  intro t u answer price
  have eq := SplitPaths.after_table A target Q x.n x.a x.reps xs
  dsimp only at eq
  have tree := FreshForest.tree valid A target Q xs pos idx
  dsimp only at tree
  unfold answer
  rw [eq,← tree]
  obtain ⟨_,_,_,μ,paid,read,_⟩ := release h head valid high input src live site
  exact ⟨μ,paid,read⟩

#print axioms TreeAppend.program
#print axioms TreeAppend.image
#print axioms TreeHead.text
#print axioms TreeHead.Cached.text
#print axioms FreshForest.pre
#print axioms ForestArgs.image
#print axioms ForestLoop.program
#print axioms FreshForest.code
#print axioms FreshForest.program
#print axioms R
#print axioms poly
#print axioms advance
#print axioms unit
#print axioms R_eq
#print axioms width_le
#print axioms budget_le
#print axioms tailPrice_le
#print axioms bound_le
#print axioms scalar_bounds
#print axioms uniform_of_estimates
#print axioms cost_le
#print axioms unit_rate
#print axioms cost_rate
#print axioms placed_tail
#print axioms release
#print axioms forest
#print axioms Boundary.dirty_forest

end CVPRelease.TreeTailRate
