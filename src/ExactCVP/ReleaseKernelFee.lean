import ExactCVP.ReleaseGroupKernel
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRectEnvelope
import ExactCVP.ReleaseKernelFeeFamilies
import ExactCVP.ReleaseKernelFeeHistory
import ExactCVP.ReleaseKernelFeeBoundary

/-!
# Uniform cost and additive allocation for the linked dense orientation

* `bounds` takes just the eight scalar inequalities. It also covers zero
  widths and empty lists. `growth_le` only needs the four fields of
  `GrowthSizes`, independently of the old address and schedule.
* `uniform` fixes both rate-zero functions before quantifying over the
  old machine states. `price_le_raw` uses the two actual join maxima.
  `price_le` gets the estimate from the original signed data instead.
  `sum_rate` and `price_rate` give rates for families with list caps.
* `draw_growth`, `store_bounds` and `returned` cover the initial drawing,
  intermediate cursors, and actual register 173. `gate_trace` gives the
  deterministic run after the draw. `execute` and `linked` use the original
  full program, its source contract, and the same observed answer law.
* `pair_warm` prices consecutive orientations. `grid` propagates widths
  from external allocations, `original` supplies the warm requests from a
  driver history, and `Batch.realize` prices supported full executions.
  Only the orientation segments are charged in those sums.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta)
open LinftySVP.Algorithm (Program State WellFormed)
open GroupGate (Data Input)
open GroupKernel (growth price finish funds program)
open Spec (Basis)

variable {m n w b pc len : ℕ} {D : Data m n} {B : Cost} {c : Schedule} {ρ δ : ℝ}

/-- Scalar interface for the caller's complete expression. The numerical
old pointer is absent from the allocation cap. The same two caps apply
before the draw and on every possible traversal. -/
theorem bounds (Z : Program) (K : ℕ) (hm : m ≤ b) (hn : n ≤ b) (hw : w ≤ b)
    (hpc : pc.size ≤ b) (hlen : len.size ≤ b)
    (hu : D.u.size ≤ b) (hv : D.v.size ≤ b) (hp : D.p.size ≤ b) :
    growth D w ≤ G n b ∧
    2*(D.Q+D.u+D.v+1) * JoinEnvelope.unitCost (m+n+D.p.size+D.u.size+D.v.size+len.size+w) +
      GroupEntry.overhead D pc (finish pc Z) + GroupEngine.reserve D (funds D Z K w pc) ≤
      (D.Q+D.u+D.v+1) * Unit D.c Z K n b := by
  have d : Sizes D w pc len b := ⟨⟨hm,hw,hu,hv⟩,hn,hp,hpc,hlen⟩
  exact ⟨growth_le d.toGrowthSizes, sum_le d Z K⟩

/-- The rate-zero factors require no fit hypothesis. All ranks, input
lengths, host texts, lists, PCs and old states are quantified after
selecting the two functions. -/
theorem uniform (c : Schedule) (Z : Program) (K : ℕ) (hb : HasRate B 0) :
    HasRate (fun n L => Unit c Z K n (B n L)) 0 ∧
    HasRate (fun n L => (G n (B n L)).size) 0 ∧
    ∀ n L m (D : Data m n) (P : Program) (s : State) (w : ℕ),
      D.c = c → Sizes D w s.pc P.length (B n L) →
      let cap := (D.Q+D.u+D.v+1) * Unit c Z K n (B n L)
      growth D w ≤ G n (B n L) ∧
      2*(D.Q+D.u+D.v+1) *
          JoinEnvelope.unitCost (m+n+D.p.size+D.u.size+D.v.size+P.length.size+w) +
        GroupEntry.overhead D s.pc (finish s.pc Z) +
        GroupEngine.reserve D (funds D Z K w s.pc) ≤ cap ∧
      (D.width s.mem ≤ B n L → ParityRows.magnitudeWidth D.xs.get ≤ B n L →
        price D P Z s K w ≤ cap) ∧
      (Input D s.mem → JoinEnvelope.Incoming D w → price D P Z s K w ≤ cap) ∧
      ∀ f ≤ D.p + growth D w, f ≤ D.p + G n (B n L) ∧ f.size ≤ growthBits n (B n L) + 1 := by
  refine ⟨Unit_rate c Z K hb,G_size_rate hb,?_⟩
  intro n L m D P s w eq d cap
  have space := growth_le d.toGrowthSizes
  have cost : D.factor * Unit D.c Z K n (B n L) = cap := by rw [eq]; rfl
  exact ⟨space,(sum_le d Z K).trans_eq cost,
    fun mem parity => (price_le_raw d mem parity Z K).trans_eq cost,
    fun input words => (price_le d input words Z K).trans_eq cost,
    fun _ le => ⟨le.trans (Nat.add_le_add_left space _), frontier_bits d.toGrowthSizes d.pointer le⟩⟩

/-- One solver clock and one constant, chosen before the size functions,
placements and executions. The grid rate includes both orientations.
The execution assertion retains the linked kernel's existing source ABI. -/
theorem linked {Z : Program} (fit : Fits c ρ δ) (solver : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧ Signed.Calls Z T ∧
      (∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ)) ∧
      (∀ B : Cost, HasRate B 0 →
        HasRate (fun n L => Unit c Z K n (B n L)) 0 ∧
        HasRate (fun n L => (G n (B n L)).size) 0 ∧
        HasRate (warmFee c Z K B) (1 - gamma c) ∧
        HasRate (gridFee c Z K B) (1 - gamma c + beta c)) ∧
      ∀ {m n w b target : ℕ} {D : Data m n} {P : Program} {s : State} {A : Basis m n}
        {t t₁ t₂ : Fin m → ℚ},
        D.c = c → GrowthSizes D w b → n ≤ b → D.p.size ≤ b → P.length.size ≤ b →
        GroupVisit.Source D A t t₁ t₂ s (funds D Z K w s.pc) target w →
        s.halted = false → WellFormed s → Guest.Placed P s.pc (program s.pc Z) →
        let cap := D.factor * Unit c Z K n b
        let law := DenseCoeff.law c A t t₁ t₂ D.shift D.xs D.ys Z T
        price D P Z s K w ≤ cap ∧ growth D w ≤ G n b ∧
        ∃ μ, FlagImage.Stage P s cap law
          (GroupState.Result D s (finish s.pc Z) (funds D Z K w s.pc)) μ ∧
          μ.map (fun y => GroupEngine.read n y.state.mem) = law ∧
          ∀ y ∈ μ.support, y.ticks ≤ cap ∧ y.state.time ≤ s.time + cap ∧
            y.state.peak ≤ s.peak + 2*cap ∧ (y.state.mem 173).toNat ≤ D.p + G n b := by
  obtain ⟨T,K,pos,rate,calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨T,K,pos,calls,rate,fun B hb => ⟨Unit_rate c Z K hb,G_size_rate hb,
    warmFee_rate fit Z K hb,gridFee_rate fit Z K hb⟩,?_⟩
  intro m n w b target D P s A t t₁ t₂ eq data rank ptr host src live wf site
  subst c
  have d := placed_sizes data rank ptr host site
  obtain ⟨le,space,μ,stage,obs,all⟩ := execute fit calls rate src live wf site d
  refine ⟨le,space,μ,stage,obs,fun y hy => ?_⟩
  obtain ⟨ticks,time,peak,_,loc,_⟩ := all y hy
  exact ⟨ticks,time,peak,loc⟩

-- Original program and the integer caps.
#print axioms GroupKernel.program
#print axioms GroupEntry.program
#print axioms GroupGate.jointText
#print axioms GroupGate.afterDraw
#print axioms GroupVisit.body
#print axioms RectKeep.program
#print axioms GroupWinner.code
#print axioms growthBits
#print axioms G
#print axioms width
#print axioms jump
#print axioms entry
#print axioms credit
#print axioms clear
#print axioms admission
#print axioms rectangle
#print axioms score
#print axioms visit
#print axioms cycle
#print axioms reserve
#print axioms Unit
#print axioms fee
#print axioms warmFee
#print axioms gridFee
#print axioms pairWidth
#print axioms pairFee
#print axioms gridRoom
#print axioms gridWidth
#print axioms dataWidth
#print axioms Boundary.host

-- Space, binary widths and the local price comparisons.
#print axioms size_self
#print axioms quota_bits
#print axioms factor_bits
#print axioms cells_bits
#print axioms capacity_bits
#print axioms increment_bits
#print axioms growth_split
#print axioms growth_size
#print axioms growth_lt
#print axioms growth_le
#print axioms G_size
#print axioms G_size_rate_of_rank
#print axioms G_size_rate
#print axioms frontier_bits
#print axioms width_rate
#print axioms label_bits
#print axioms cursor_bits
#print axioms widths
#print axioms Widths.loaderAddress
#print axioms Widths.clearAddress
#print axioms Widths.scoreAddress
#print axioms Widths.one
#print axioms visit_rows_mono
#print axioms search_mono
#print axioms localUnit_mono
#print axioms tile_le
#print axioms rectangle_rate
#print axioms jump_le
#print axioms transfers_le
#print axioms entry_le
#print axioms loader_le
#print axioms credit_le
#print axioms clear_le
#print axioms allowance_le
#print axioms save_le
#print axioms score_le
#print axioms work_le
#print axioms first_le
#print axioms last_le
#print axioms funds_le
#print axioms unitCost_mono
#print axioms join_width_le
#print axioms reserve_le
#print axioms sum_le
#print axioms price_le_sum
#print axioms price_le
#print axioms price_le_of_memory
#print axioms pre_raw
#print axioms price_le_raw

-- Functions of the original rank and wire length.
#print axioms jump_rate
#print axioms budget_rate
#print axioms entry_rate
#print axioms loader_rate
#print axioms credit_rate
#print axioms clear_rate
#print axioms admission_rate
#print axioms score_rate
#print axioms visit_rate
#print axioms reserve_rate
#print axioms Unit_rate_of_rank
#print axioms Unit_rate
#print axioms growth_size_rate
#print axioms fee_rate
#print axioms price_rate
#print axioms sum_rate
#print axioms warmFee_rate
#print axioms gridFee_rate
#print axioms schedule_rate

-- Physical interfaces, two-call and grid estimates.
#print axioms draw_growth
#print axioms current
#print axioms store_bounds
#print axioms gate_placed
#print axioms placed_sizes
#print axioms gate
#print axioms gate_trace
#print axioms returned
#print axioms execute
#print axioms GrowthSizes.mono
#print axioms Sizes.mono
#print axioms pairWidth_rate
#print axioms pairWidth_ge
#print axioms pair
#print axioms next_of_result
#print axioms pairFee_rate
#print axioms pair_warm
#print axioms gridRoom_size_rate
#print axioms gridWidth_rate
#print axioms propagated_rate
#print axioms Progress.of_results
#print axioms Progress.bound
#print axioms grid
#print axioms Batch.actual
#print axioms dataWidth_rate
#print axioms warm_ready
#print axioms history
#print axioms original
#print axioms Batch.realize

-- Main results and boundary tests.
#print axioms bounds
#print axioms uniform
#print axioms linked
#print axioms Boundary.relocate
#print axioms Boundary.empty
#print axioms Boundary.site
#print axioms Boundary.host_bits
#print axioms Boundary.singleton
#print axioms Boundary.routed
#print axioms Boundary.at_limit
#print axioms Boundary.one_more
#print axioms Boundary.overflow
#print axioms Boundary.signed_entry

end CVPRelease.KernelFee
