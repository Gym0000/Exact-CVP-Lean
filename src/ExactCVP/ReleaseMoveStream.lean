import ExactCVP.ReleaseMoveOne
import ExactCVP.ReleaseTraverse
import ExactCVP.ReleaseForestInput
import ExactCVP.ReleaseMoveStreamBoundary

/-!
# The runtime-counted movement stream

Place `code pc S` anywhere in a live caller. Register 105 holds the
positive count. The other input registers and matrix follow `MoveOne.Entry`.
The destination reserves k rows and the word preceding the matrix holds
the persistent count. Neither needs initialization. The three setup
instructions precede one draw site, one reset, six stride and countdown
instructions, and a single signed jump back to the draw.

* `complete` gives the segment, the full labelled iid law, the joint row
  law, the return frame and the resource bounds from the physical inputs.
* `Run.index` locates each call on that execution. Its `Event` keeps the
  supported draw, classified exit, reset, actual charges and branch.
* `Run.stored` proves that final memory retains all the tapes and rows.
  Register 212 is the initial frontier plus the sum of actual strides.
* `sample` and `moving` give the scheduled versions. `Run.prefix` allows
  any shorter scheduled depth to consume this very same memory.
* `Boundary.empty`, `single`, `mixed` and `malformed` cover zero rank,
  fall-through, variable allocations and physical parser failure.
-/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

open GDD.Prob (iidList)
open LinftySVP.Algorithm (space)

variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}

/-- A row-valued segment for a client that needs only the ordered sample.
The final state and elapsed ticks are unchanged by forgetting the labels. -/
theorem Run.output {μ : PMF (Exit (List (Label m n h)))}
    (g : Run H S τ A X e P b o h u k s μ) :
    ∃ ξ : PMF (Exit (List (Coeff n))),
      Segment H s (budget S τ A X e P h u k s.pc) ξ ∧
      ξ.map Exit.value = iidList ((NetTape.draw A (NetCall.service S τ) h).map
        (Moves.clip A u)) k ∧
      ξ.map (fun x => (x.state,x.ticks)) = μ.map (fun z => (z.state,z.ticks)) ∧
      ∀ x ∈ ξ.support, x.value = read x.state.mem n o k ∧
        ∃ z ∈ μ.support, x.state = z.state ∧ x.ticks = z.ticks ∧
          Result H S τ A X e P b o h u k s z := by
  refine ⟨_,g.segment.map (List.map row),?_,?_,?_⟩
  · rw [PMF.map_comp,← g.readLaw]
    exact IssuedClip.Flow.map_on fun z hz => (g.stored hz).rows.symm
  · rw [PMF.map_comp]
    rfl
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact ⟨(g.stored hz).rows.symm,z,hz,rfl,rfl,g.result hz⟩

/-- Complete interface at a positive runtime count. No price, guest
outcome, decoder agreement or intermediate transition is a hypothesis.
All observations and bounds use one distribution of physical exits. -/
theorem complete (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (entry : MoveOne.Entry P b o u h e X s.mem)
    (positive : 0 < k) (count : s.mem 105 = (k : ℤ))
    (scratch : 258 ≤ b-1) (outputEnd : o+k*n ≤ P)
    (apart : Disjoint (rg b (m*n)) (rg o (k*n))) (away : b-1 ∉ rg o (k*n))
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (code s.pc S)) :
    let T := Rect.cost hs
    let B := budget S T A X e P h u k s.pc
    let D := cap P k h A
    ∃ μ, Run H S T A X e P b o h u k s μ ∧ Segment H s B μ ∧
      (∀ N ≥ B, run H N s = μ.bind (fun z => run H (N-z.ticks) z.state)) ∧
      B ≤ k * (initFee D s.pc + allowance S T A X e h u D (s.pc+3)) ∧
      μ.map Exit.value = iidList (trial S T A h u) k ∧
      μ.map (fun z => read z.state.mem n o k) =
        iidList ((NetTape.draw A (NetCall.service S T) h).map (Moves.clip A u)) k ∧
      ∀ z ∈ μ.support, z.value.length = k ∧ z.ticks ≤ B ∧
        z.state ∈ (run H z.ticks s).support ∧ z.state.pc = s.pc + (844 + 16*S.length) ∧
        z.state.halted = false ∧ WellFormed z.state ∧ z.state.time ≤ s.time+B ∧
        z.state.peak ≤ s.peak+2*B ∧ space z.state.mem ≤ s.peak+2*B ∧
        read z.state.mem n o k = z.value.map row ∧ tapes A h z.state.mem P k = z.value.map Prod.fst ∧
        z.state.mem (b-1) = 0 ∧ z.state.mem 104 = ((o+k*n : ℕ) : ℤ) ∧
        z.state.mem 212 = ((P+used z.value : ℕ) : ℤ) ∧
        P < P+used z.value ∧ P+used z.value ≤ P + k * MoveOne.increment h A ∧
        Guest.Clean (P+used z.value) z.state.mem ∧ Edge.TableAt z.state.mem b X ∧
        (∀ i, 258 ≤ i → i < P → i ≠ b-1 → i ∉ rg o (k*n) → z.state.mem i = s.mem i) ∧
        SameOutside (changes P b o n k (used z.value)) s.mem z.state.mem := by
  intro T B D
  obtain ⟨μ,g⟩ := physical hs full pos rep
    ⟨entry,positive,count,scratch,outputEnd,apart,away⟩ live well site
  refine ⟨μ,g,g.segment,g.segment.resume,linear positive,g.joint,g.readLaw,?_⟩
  intro z hz
  have r := g.result hz
  have pc := r.pc
  rw [length] at pc
  have space_le : space z.state.mem ≤ z.state.peak := r.well
  obtain ⟨cnt,dest,base,lt,hi,clean,left,keep⟩ := g.exit hz
  exact ⟨r.length,r.ticks,r.member,pc,r.live,r.well,r.time,r.peak,space_le.trans r.peak,
    r.stored.rows,r.stored.bits,cnt,dest,base,lt,hi,clean,left,keep,r.frame⟩

/-- At the public height the prescribed repetition count is always positive. -/
theorem sample (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (d confidence : ℕ)
    (height : h = Moves.height A u) (reps : k = Moves.repetitions h d confidence)
    (entry : MoveOne.Entry P b o u h e X s.mem)
    (count : s.mem 105 = (k : ℤ)) (scratch : 258 ≤ b-1) (outputEnd : o+k*n ≤ P)
    (apart : Disjoint (rg b (m*n)) (rg o (k*n))) (away : b-1 ∉ rg o (k*n))
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (code s.pc S)) :
    let T := Rect.cost hs
    ∃ μ, Run H S T A X e P b o h u k s μ ∧
      μ.map (fun z => read z.state.mem n o k) =
        RobustNet.sample A (NetCall.service S T) u d confidence := by
  have positive : 0 < k := reps.symm ▸ repetitions_pos h d confidence
  obtain ⟨μ,g⟩ := physical hs full pos rep
    ⟨entry,positive,count,scratch,outputEnd,apart,away⟩ live well site
  exact ⟨μ,g,g.sample height reps⟩

/-- The fair movement supply of the forest driver, including all its shorter prefixes. -/
theorem moving (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (c : CVP.Parameters.Schedule)
    (confidence : ℕ) (grid : u = Moves.gridExponent A) (height : h = Moves.height A u)
    (reps : k = Moves.repetitions h (CVP.Parameters.hot c n) confidence)
    (entry : MoveOne.Entry P b o u h e X s.mem)
    (count : s.mem 105 = (k : ℤ)) (scratch : 258 ≤ b-1) (outputEnd : o+k*n ≤ P)
    (apart : Disjoint (rg b (m*n)) (rg o (k*n))) (away : b-1 ∉ rg o (k*n))
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (code s.pc S)) :
    let T := Rect.cost hs
    ∃ μ, Run H S T A X e P b o h u k s μ ∧
      μ.map (fun z => read z.state.mem n o k) =
        ForestInput.moving A RecPlan.fair (NetCall.service S T) c confidence ∧
      ∀ d ≤ CVP.Parameters.hot c n,
        μ.map (fun z => ForestInput.prefixOf A d confidence (read z.state.mem n o k)) =
          RobustNet.sample A (NetCall.service S T) (Moves.gridExponent A) d confidence := by
  obtain ⟨μ,g,_⟩ := sample hs full pos rep _ _ height reps entry count scratch outputEnd
    apart away live well site
  exact ⟨μ,g,g.moving grid height reps,fun _ hd => g.prefix grid height reps hd⟩

/- Fixed programs and readers. -/
#print axioms initOps
#print axioms advanceOps
#print axioms initText
#print axioms advanceText
#print axioms initProgram
#print axioms advanceProgram
#print axioms MoveOne.code
#print axioms MoveOne.resetProgram
#print axioms resetPC
#print axioms advancePC
#print axioms testPC
#print axioms endPC
#print axioms loop
#print axioms code
#print axioms row
#print axioms readRow
#print axioms readTape
#print axioms wireSize
#print axioms read
#print axioms stride
#print axioms used
#print axioms tapes

/- Layout, relocations and physical blocks. -/
#print axioms init_size
#print axioms advance_size
#print axioms init_det
#print axioms advance_det
#print axioms length
#print axioms end_eq
#print axioms embedded
#print axioms parts
#print axioms init_exact
#print axioms advance_exact
#print axioms Room.head
#print axioms Room.tail
#print axioms Ports.entry
#print axioms init_keep
#print axioms advance_keep
#print axioms init_runs
#print axioms advance_runs
#print axioms start
#print axioms advance
#print axioms tail_ge
#print axioms Control.law
#print axioms Control.time
#print axioms Control.keep
#print axioms resume

/- Segment construction, stopping times and bills. -/
#print axioms price_le
#print axioms once
#print axioms step
#print axioms Entry.room
#print axioms linear
#print axioms iid_mapM
#print axioms start_ready
#print axioms assemble
#print axioms physical
#print axioms Run.visit
#print axioms used_cons
#print axioms used_eq
#print axioms wireSize_eq
#print axioms readRow_eq
#print axioms readTape_eq
#print axioms cursor_eq
#print axioms stride_ge
#print axioms Ports.unique
#print axioms turn_cycle
#print axioms Cycle.event
#print axioms Event.cursor
#print axioms Event.limited
#print axioms Event.ports
#print axioms Event.high
#print axioms Event.stored
#print axioms Event.tape
#print axioms Event.finish
#print axioms Event.bill

/- Readback, law and support. -/
#print axioms read_length
#print axioms read_get
#print axioms Stored.cons
#print axioms stored
#print axioms Run.stored
#print axioms map_iid
#print axioms trial_row
#print axioms Run.observationLaw
#print axioms Run.readLaw
#print axioms Run.sample
#print axioms Run.moving
#print axioms Run.prefix
#print axioms repetitions_pos
#print axioms cap_size
#print axioms Run.finish
#print axioms Run.result
#print axioms Run.rowAt
#print axioms Run.exit
#print axioms Run.charge
#print axioms follow
#print axioms path_member
#print axioms locate
#print axioms Run.index
#print axioms mem_iid
#print axioms mem_trial
#print axioms Run.history
#print axioms Run.realize
#print axioms Run.insert
#print axioms local_label
#print axioms asked_label

/- Tests and public theorems. -/
#print axioms Event.reply
#print axioms Event.missing
#print axioms Event.zero_reply
#print axioms Event.cutoff
#print axioms Boundary.empty_step
#print axioms Boundary.initial_high
#print axioms Boundary.empty_entry
#print axioms Boundary.empty_words
#print axioms Boundary.zero_rows
#print axioms Boundary.empty
#print axioms Boundary.malformed
#print axioms Boundary.single
#print axioms Boundary.mixed
#print axioms Run.output
#print axioms complete
#print axioms sample
#print axioms moving

end CVPRelease.MoveStream
