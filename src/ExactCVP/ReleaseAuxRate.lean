import ExactCVP.ReleaseAuxWalk
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseAuxRateBoundary

/-!
# Auxiliary reverse conversion, publication and selection

Build ReleaseAuxRate with suffixes Polynomial, Bounds, Frame, Counts,
Uniform, Walk, Prefix, Text, Chart, Publish, Placed, Selection, Family,
Measure, Boundary, then this entry.

* `release` charges the actual three components. Its cursor starts before
  the shared conversion. The tree increment enters the per-slot
  charge through its bit length. `Frame.split` isolates the unchanged forest price.
* `width_iff` characterizes the maximum over the physical finite support.
  `measured` needs no external bounds. `Unit_poly` and `Extra_poly` give
  nonnegative polynomial certificates of degrees six and two.
* `original` applies uniformly to every filtered original wire and every
  covered descendant. Use `hot_rank` or `cold_rank` for the rank power.
  `from_build` derives the pointer and child widths. `actual_space` prices
  the additional tree reservation when a numerical step rate is available.
* `placed` starts with the existing layer return. `Prepared.library` and
  `Prepared.traced` give the precise deterministic runs on either side of
  the random dispatch. `physical` is the shorter walk-only client.
  `Result.ports` and `Prepared.preserved` apply on every supported exit.

The earlier layer and the internal price of ForestSwitch remain separate.
The space measure here is the increment of the free address in RAM words.
-/

namespace CVPRelease.AuxRate

open CVP.Parameters (Cost HasRate expTwo)
open LinftySVP.Algorithm (Program State run)
open Spec (Basis cvpBits)
open ForestLoop (cursor)
open CVPRelease.Flow (Exit)

variable {a : Frame} {b n L : ℕ} {R B : Cost} {r : ℝ}

/-- The fixed shared part is paid once. All repetitions and the cap
are those of the physical auxiliary branch. -/
theorem release (h : Sizes a b) :
    let u := a.batch
    let N := Cover.repetitions a.l (Regime.pad a.n) (6+Regime.logarithm a.n)
    let K := 2^(a.l+4*Regime.pad a.n)
    u.d = 0 ∧ u.count = N ∧ u.cap = K ∧ u.slots = N*K ∧
    AuxWalk.width a.args a.A a.t a.Q a.xs a.D ≤ b ∧
    (∀ rs ∈ a.raw.support, a.D.width rs ≤ b) ∧
    AuxChart.cost a.X a.y a.z a.hk a.f a.pc +
      AuxPublish.cost a.D a.next a.i (a.pc+223) a.xs.length +
      AuxFinish.completionCost u a.step (a.pc+271+3175) a.m a.width ≤
        (u.slots+1)*Unit b ∧
    AuxRows.next u.n a.k a.f + 8 + AuxFinish.growth u a.step ≤
      a.f + ((u.slots+1)*Extra b + N*a.step) ∧
    ∀ p len, a.chart + a.publish +
      AuxWalk.price a.args a.A a.t a.Q a.xs a.D p len (a.pc+271) ≤
        a.forest p len + (u.slots+1)*Unit b := by
  intro u N K
  have est := estimate h
  have slots : u.slots = N*K :=
    congrArg₂ Nat.mul a.count_eq a.cap_eq
  refine ⟨rfl,a.count_eq,a.cap_eq,slots,est.width,fun rs mem => (h.each rs mem).2,
    est.charge,est.frontier,fun p len => ?_⟩
  exact (a.split p len).trans_le (Nat.add_le_add_left est.charge _)

/-- The exponent and polynomial degree work simultaneously for all
original inputs, passing grid positions and smaller auxiliary ranks.
The constants can depend on the slack but never on a selected path. -/
theorem original {d : ℕ → ℕ} (hr : 0 ≤ r) (q : RankRate (residual d) r)
    (hb : HasRate B 0) :
    ∃ k : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℕ, 0 < C ∧
      ∀ m n (A G : Basis m n) (t : Fin m → ℚ) (v : ℚ) (a : Frame),
      let L := (cvpBits A t).length
      let budget := (C:ℝ) * expTwo ((r+η)*n) * ((L:ℝ)+1)^k
      0 < n → a.n = n → a.m = m → v ∈ GridSolve.positions G (d n) →
      a.l ≤ n-(Projector.step G v n).cut.val →
      a.i = (Projector.step a.A a.Q a.n).index → Fields a (B n L) →
      a.batch.count ≤ copies n n ∧ a.batch.slots ≤ slots n (n-16*d n) ∧
      (a.charge:ℝ) ≤ budget ∧
      (a.growth:ℝ) ≤ budget + (a.batch.count:ℝ)*a.step := by
  obtain ⟨k,bound⟩ := uniform hr q hb
  refine ⟨k,fun η he => ?_⟩
  obtain ⟨C,pos,all⟩ := bound η he
  refine ⟨C,pos,?_⟩
  intro m n A G t v a L budget hn orig dim mem down idx fields
  have covered := of_position (d := d) (B := B) A t mem down dim orig hn idx fields
  exact ⟨covered.count,(a.slots_eq.le.trans (by
    rw [orig]; exact slots_mono n (truncated mem down))),all n L a covered⟩

/-- At every host placement, the deterministic and stochastic portions
have a common exit law. The clock includes the forest at its actual site.
The old memory in the postcondition is the live published memory. -/
theorem placed {w : Layer a} {v : State} {P : Program}
    (h : Covered R B n L a) (e : Entry w v) (site : Guest.Placed P a.pc (program a.pc)) :
    let cost := a.forest w.ports P.length + fee R B n L
    let growth := room R B n L + a.batch.count*a.step
    ∃ u z k μ, Prepared w P v u z k ∧ Result a P v z.mem cost growth μ ∧
      μ.map (AuxFinish.readPair a.batch.n) = a.raw.map (fun xs => (xs,a.D.select xs)) ∧
      ∀ y ∈ μ.support, let s := y.state
        s ∈ (run P y.ticks v).support ∧ y.ticks ≤ cost ∧ s.time ≤ v.time+cost ∧
        s.pc = a.pc+3931 ∧ s.halted = false ∧
        s.mem 41 = (y.value.length:ℤ) ∧ TrimRAM.readRows a.batch.n s.mem = y.value ∧
        Edge.TableAt s.mem (s.mem 218).toNat y.value.get ∧
        s.mem 113 = (cursor s:ℤ) ∧ Guest.Clean (cursor s) s.mem ∧
        cursor s ≤ a.f+growth ∧ (∀ j, 256 < j → j < a.f → s.mem j = v.mem j) := by
  intro cost growth
  obtain ⟨u,z,k,prep⟩ := prepare e site
  obtain ⟨μ,run⟩ := prep.execute
  obtain ⟨_,charge,space⟩ := h.bounds
  have paid := run.mono (Nat.add_le_add_left charge _) space
  refine ⟨u,z,k,μ,prep,paid,paid.pair,fun y hy => ?_⟩
  obtain ⟨post,time⟩ := paid.stage.post y hy
  exact ⟨paid.stage.segment.physical _ hy,paid.stage.segment.bounded _ hy,time,
    post.pc_eq,post.live,post.count,post.read,post.cells,post.free,post.clean,
    paid.limit _ hy,(prep.preserved paid y hy).1⟩

-- Executable fragments, text and scalar polynomials.
#print axioms AuxRows.text
#print axioms AuxChart.program
#print axioms AuxFinish.initText
#print axioms AuxPublish.program
#print axioms ForestSwitch.program
#print axioms AuxFinish.caller
#print axioms AuxWalk.program
#print axioms transfer
#print axioms chartText
#print axioms headerText
#print axioms publishText
#print axioms prefixText
#print axioms program
#print axioms rows
#print axioms publication
#print axioms selection
#print axioms Unit
#print axioms Extra
#print axioms copies
#print axioms cap
#print axioms slots
#print axioms quota
#print axioms residual
#print axioms combineFields
#print axioms scale
#print axioms fee
#print axioms room
#print axioms space

-- Support, pointwise and original-input bounds.
#print axioms rows_poly
#print axioms publication_poly
#print axioms selection_poly
#print axioms Unit_poly
#print axioms Extra_poly
#print axioms polynomial
#print axioms Unit_rate
#print axioms Extra_rate
#print axioms offset
#print axioms next_bits
#print axioms base_bits
#print axioms transfer_le
#print axioms header_le
#print axioms chart_le
#print axioms publish_le
#print axioms Small.cursor
#print axioms finish_poly
#print axioms combine
#print axioms growth_eq
#print axioms finish_le
#print axioms end_eq
#print axioms end_le
#print axioms Frame.hk
#print axioms Frame.rank_eq
#print axioms Frame.count_eq
#print axioms Frame.cap_eq
#print axioms Frame.slots_eq
#print axioms Frame.frontier
#print axioms Sizes.columns
#print axioms Sizes.small
#print axioms Sizes.width
#print axioms Sizes.each
#print axioms Frame.split
#print axioms width_iff
#print axioms estimate
#print axioms release
#print axioms emit
#print axioms slots_eq
#print axioms copies_mono
#print axioms slots_mono
#print axioms cap_mono
#print axioms pad_rate
#print axioms residual_rate
#print axioms truncated
#print axioms hot_nonneg
#print axioms cold_nonneg
#print axioms quota_rate
#print axioms copies_rate
#print axioms hot_rank
#print axioms cold_rank
#print axioms scale_rate_zero
#print axioms fee_rate
#print axioms room_rate
#print axioms space_rate
#print axioms tree_space_rate
#print axioms Covered.count
#print axioms Covered.slots
#print axioms Covered.cap
#print axioms Covered.sizes
#print axioms Covered.bounds
#print axioms Covered.space
#print axioms of_input
#print axioms of_position
#print axioms child_bits
#print axioms fieldBits_rate
#print axioms combineFields_rate
#print axioms from_build
#print axioms uniform
#print axioms actual
#print axioms actual_space
#print axioms schedule
#print axioms original
#print axioms measure_sizes
#print axioms Sizes.measure_le
#print axioms measured
#print axioms measured_rate

-- Placement, elapsed time, memory, readback and boundary results.
#print axioms prefix_size
#print axioms prefix_clean
#print axioms code_seq
#print axioms Path.join
#print axioms Path.localRun
#print axioms Path.library
#print axioms movement
#print axioms text_eq
#print axioms length
#print axioms Descriptor.after
#print axioms Entry.count
#print axioms Entry.chart
#print axioms Entry.start
#print axioms Entry.packed
#print axioms chart_path
#print axioms header_path
#print axioms publish_path
#print axioms prepare
#print axioms Result.mono
#print axioms Result.before
#print axioms select
#print axioms prefix_run
#print axioms walk
#print axioms physical
#print axioms Prepared.library
#print axioms Prepared.execute
#print axioms Result.ports
#print axioms Prepared.preserved
#print axioms Prepared.traced
#print axioms Selection.library
#print axioms execute
#print axioms placed
#print axioms Boundary.smallest
#print axioms Boundary.counts
#print axioms Boundary.oversaved
#print axioms Boundary.huge
#print axioms Boundary.negative
#print axioms Boundary.no_rows
#print axioms Boundary.start
#print axioms Boundary.relocated
#print axioms Boundary.signed

end CVPRelease.AuxRate
