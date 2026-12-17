import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseMoveCount
import ExactCVP.ReleaseMoveStream
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseGridArgsRelocate

/-!
# Grid arguments for a single chronological scan

`release` is the complete raw-register contract for the 40-instruction
fragment `code pc`. It accepts the original list base in 224, the actual
height in 231, rank in 240, schedule divisor in 251 and movement count
in 105. No scratch initialization is required. The only writes are to
120 through 130 and compiler control cell 256.

| Register | Retained value |
| --- | --- |
| 120 | hot depth |
| 121 | cold depth |
| 122 | number of label bits |
| 123 | hot table parameter |
| 124 | direct table parameter |
| 125 | trials per ordered scale pair |
| 126 | forest repetitions at confidence four |
| 127 | rows of the cold prefix |

`release_tolerance` is independent and uses the saved 122. It accepts
132/133 and writes 134/135. `grid_handoff` identifies the tolerance
when the caller supplies a pair from the grid. Neither fragment draws
bits, traverses a list or requests a service.

`Physical.chronological` proves exact agreement of the two families
with the chronological laws. `Returns.joint` and `Returns.program`
connect a previous physical movement stream to the stored lists and
the solver. These interpretations do not change the instruction texts.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open DenomRAM (addrLen addrLen_eq)
open GridRAM (WriteBound)

variable {m n : ℕ} {s : Memory}

/-- A single exit memory and exact tick count work at all placements.
The original-array conclusions use the high-memory convention only for
the array being interpreted. The execution itself has no base restriction. -/
theorem release (A : Basis m n) (c : Schedule) (o : ℕ) (hq : 0 < c.q)
    (rank : s 240 = (n : ℤ)) (divisor : s 251 = (c.q : ℤ))
    (level : s 231 = (Moves.height A (Moves.gridExponent A) : ℤ))
    (count : s 105 = (Moves.repetitions (Moves.height A (Moves.gridExponent A)) (hot c n) 4 : ℤ))
    (base : s 224 = (o : ℤ)) :
    let H := Moves.height A (Moves.gridExponent A)
    let k := Moves.repetitions H (hot c n) 4
    let T := ticks c n
    let B := width n H c.q.size
    T ≤ 32 + 665*n ∧
    Runs (window B) text s T writes (Physical A c o s) ∧
    ∃ v, Steps (window B) text s v T ∧ PrefixIn text s T writes ∧ SameOutside writes s v ∧
      Physical A c o s v ∧ Input c n H o v ∧ Counters c n H v ∧
      (256 < o → ForestInput.prefixOf A (cold c n) 4 (MoveStream.read s n o k) =
          MoveStream.read v n (v 224).toNat (v 127).toNat ∧
        ForestInput.prefixOf A (hot c n) 4 (MoveStream.read s n o k) =
          MoveStream.read s n o k ∧
        ∀ t search, turns A t v search = GridOrder.turns A t c (MoveStream.read s n o k) search ∧
          (turns A t v search).length =
            (coldScales A v).length + (1 + (coldScales A v).length *
              ((hotScales A v).length * (v 125).toNat))) ∧
      ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (code x.pc) →
        ∃ z, z.mem = v ∧ Placed text writes B T P x z ∧ run P T x = PMF.pure z ∧
          z.pc = x.pc+40 ∧ z.halted = false ∧ WritePrefix P x T writes ∧
          Chunks.Follows P x (List.replicate T none) ∧ WriteBound P x T (tempBits B) ∧
          z.time ≤ x.time + timeBudget n H c.q.size (addrLen x.pc) ∧
          z.peak ≤ max x.peak (space s + extraSpace 12 B) ∧
          (∀ j ≤ T, ∀ y ∈ (run P j x).support, y.halted = false ∧
            SameOutside writes s y.mem ∧ Input c n H o y.mem ∧ High s y.mem ∧
            y.time ≤ x.time + timeBudget n H c.q.size (addrLen x.pc)) ∧
          ∀ fuel, run P (T+fuel) x = run P fuel z := by
  intro H k T B
  have raw : Input c n (height A) o s := ⟨rank, divisor, level, count, base⟩
  obtain ⟨v, path, post⟩ := physical_exact hq raw
  refine ⟨ticks_le c n, path.runs post, v, path.steps, path.writes, path.frame, post,
    post.result.input, post.result.counters, ?_, ?_⟩
  · intro ho
    have pre := post.prefixes ho
    refine ⟨pre.2.1, pre.2.2.1, ?_⟩
    intro t f
    have order := post.chronological ho t f
    exact ⟨order.1, order.2.1⟩
  · rintro P x rfl live here
    obtain ⟨z, eq, call⟩ := place path regular (by rw [text_size]; decide) direct rfl live here
    refine ⟨z, eq, call, call.law, by rw [call.pc, text_size], call.live, call.frame,
      call.silent, call.words, call.time text_size (ticks_le c n), ?_, ?_, call.resume⟩
    · rw [← writes_card]
      exact call.peak_at low_writes le_rfl call.member
    · intro j le y hy
      obtain ⟨on, fr, _⟩ := call.prefix_at le hy
      exact ⟨on, fr, raw.keep fr, high fr, call.time_at text_size (ticks_le c n) le hy⟩

/-- No reduced-fraction premise. The input pair and all eight saved
counters survive every prefix. The denominator is copied exactly. -/
theorem release_tolerance (c : Schedule) (n x y : ℕ)
    (tags : s 122 = (labels c n : ℤ)) (num : s 132 = (x : ℤ)) (den : s 133 = (y : ℤ))
    (hx : 0 < x) (hy : 0 < y) :
    let B := toleranceWidth n x.size y.size
    Runs (window B) toleranceText s 3 toleranceWrites (Tolerance c n x y) ∧
    ∃ v, Steps (window B) toleranceText s v 3 ∧ PrefixIn toleranceText s 3 toleranceWrites ∧
      SameOutside toleranceWrites s v ∧ Tolerance c n x y v ∧
      v 134 = ((labels c n * x : ℕ) : ℤ) ∧ v 135 = (y : ℤ) ∧ 0 < v 135 ∧
      (v 134 : ℚ) / (v 135 : ℚ) = ActualTags.tolerance c n ((x:ℚ)/y) ∧
      ∀ (P : Program) (a : State), a.mem = s → a.halted = false →
        At P a.pc (toleranceCode a.pc) →
        ∃ z, z.mem = v ∧ Placed toleranceText toleranceWrites B 3 P a z ∧
          run P 3 a = PMF.pure z ∧ z.pc = a.pc+3 ∧ z.halted = false ∧
          z.time ≤ a.time + toleranceTime n x.size y.size (addrLen a.pc) ∧
          z.peak ≤ max a.peak (space s + extraSpace 2 B) ∧
          (∀ j ≤ 3, ∀ w ∈ (run P j a).support, SameOutside toleranceWrites s w.mem ∧
            High s w.mem ∧ ∀ i, 120 ≤ i → i ≤ 133 → w.mem i = s i) ∧
          ∀ fuel, run P (3+fuel) a = run P fuel z := by
  intro B
  obtain ⟨v, path, out⟩ := tolerance_exact tags ⟨num, den⟩ hx hy
  refine ⟨path.runs out, v, path.steps, path.writes, path.frame, out, out.target.1, out.target.2,
    out.positive, (ratioAt_eq v 134).symm.trans out.value, ?_⟩
  rintro P a rfl live here
  obtain ⟨z, eq, call⟩ := place path tolerance_regular (by rw [tolerance_size]; decide)
    tolerance_direct rfl live here
  refine ⟨z, eq, call, call.law, call.pc, call.live, call.time tolerance_size le_rfl, ?_, ?_,
    call.resume⟩
  · have low : ∀ i ∈ toleranceWrites, i ≤ 256 := by simp [toleranceWrites]
    have bound := call.peak_at low le_rfl call.member
    rw [show toleranceWrites.card = 2 by decide] at bound
    exact bound
  · intro j le w hw
    have fr := call.frame.frame j le w hw
    exact ⟨fr, tolerance_high fr, fun i _ hi => fr i (by simp [toleranceWrites]; omega)⟩

/- Fixed program definitions and cost formulas. -/
#print axioms depthOps
#print axioms tableOps
#print axioms seedOps
#print axioms doubleOps
#print axioms power
#print axioms bridgeOps
#print axioms divideOps
#print axioms prepare
#print axioms powers
#print axioms text
#print axioms code
#print axioms toleranceOps
#print axioms toleranceText
#print axioms toleranceCode
#print axioms shift
#print axioms ticks
#print axioms width
#print axioms clock
#print axioms tempBits
#print axioms extraSpace
#print axioms timeBudget
#print axioms toleranceWidth
#print axioms toleranceTime
#print axioms hotRows
#print axioms coldRows
#print axioms height
#print axioms hotCount
#print axioms coldCount
#print axioms listCall
#print axioms directCall
#print axioms hotCall
#print axioms hotTrial
#print axioms coldScales
#print axioms hotScales
#print axioms ratioAt
#print axioms margin
#print axioms gridValues

/- Arithmetic, execution, arbitrary callers and readback. -/
#print axioms nested
#print axioms shift_le
#print axioms factorization
#print axioms quotient
#print axioms pair_count
#print axioms forest_count
#print axioms mem_writes
#print axioms Input.keep
#print axioms text_size
#print axioms code_length
#print axioms clean
#print axioms direct
#print axioms regular
#print axioms code_shift
#print axioms embedded
#print axioms ticks_le
#print axioms window_fits
#print axioms double_exact
#print axioms loop_exact
#print axioms power_exact
#print axioms depth_exact
#print axioms table_exact
#print axioms seed_exact
#print axioms prepare_exact
#print axioms bridge_exact
#print axioms divide_exact
#print axioms powers_exact
#print axioms exact_in
#print axioms execution
#print axioms runs
#print axioms polynomial_runs
#print axioms clock_bound
#print axioms place
#print axioms Placed.law
#print axioms Placed.member
#print axioms Placed.resume
#print axioms Placed.time
#print axioms Placed.time_at
#print axioms Placed.prefix_at
#print axioms Placed.space_at
#print axioms Placed.peak_at
#print axioms time_formula
#print axioms low_writes
#print axioms writes_card
#print axioms placed_run
#print axioms tolerance_size
#print axioms tolerance_length
#print axioms tolerance_clean
#print axioms tolerance_direct
#print axioms tolerance_regular
#print axioms tolerance_shift
#print axioms tolerance_embedded
#print axioms ratioAt_eq
#print axioms Tolerance.decode
#print axioms Tolerance.physical
#print axioms tolerance_exact_in
#print axioms tolerance_exact
#print axioms tolerance_runs
#print axioms Result.keep
#print axioms tolerance_placed
#print axioms tolerance_formula
#print axioms high
#print axioms tolerance_high
#print axioms High.trans
#print axioms High.words
#print axioms High.grid
#print axioms High.read
#print axioms High.tapes
#print axioms read_take
#print axioms prefix_bound
#print axioms Result.samples
#print axioms Result.original
#print axioms Samples.both
#print axioms gridValues_eq
#print axioms pair_positive
#print axioms Result.formulas
#print axioms physical
#print axioms physical_exact
#print axioms physical_runs
#print axioms Physical.prefixes
#print axioms Physical.filters
#print axioms Physical.chronological
#print axioms Samples.addresses
#print axioms Counters.margin
#print axioms Counters.shape
#print axioms Samples.direct_eq
#print axioms Samples.hot_eq
#print axioms Samples.trial_eq
#print axioms Samples.handoff
#print axioms Samples.turns_eq
#print axioms Samples.order
#print axioms handoff_exact
#print axioms handoff
#print axioms Handoff.trial
#print axioms grid_handoff
#print axioms keep_pair
#print axioms returns
#print axioms Returns.joint
#print axioms Returns.program
#print axioms Returns.stored
#print axioms stream
#print axioms release
#print axioms release_tolerance

/- Boundary executions. -/
#print axioms Boundary.zero_rank
#print axioms Boundary.below_divisor
#print axioms Boundary.first_label
#print axioms Boundary.first_cold
#print axioms Boundary.unreduced
#print axioms Boundary.zero_margin
#print axioms Boundary.fixture_input
#print axioms Boundary.relocated
#print axioms Boundary.tolerance_relocated

end CVPRelease.GridArgs
