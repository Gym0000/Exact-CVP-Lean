import ExactCVP.ReleaseWarmClear
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseHotSetupHandoff
import ExactCVP.ReleaseHotSetupGate
import ExactCVP.ReleaseHotSetupLaw
import ExactCVP.ReleaseHotSetupBoundary
import ExactCVP.ReleaseHotSetupChecks

/-!
# Hot trial setup from the original canonical wire

The two fixed returning texts are `sampled` (465 instructions) and `text`
(820 instructions). Both start with the same 31 instructions. Register 239
points at the two headers of Input.fields, 240 and 241 are n and m, and
212 is F. Neither the field width nor a derived pointer is supplied.
The next instructions are literally WarmClear.sampled or Caches.trialText.
The last 13 instructions restore 239 through 241, publish the new cursor
in 212, and reconstruct the movement pointer in 224.

The tape starts at F. Two normalized pairs per row follow the n tags.
Two unused addresses protect even the empty header at F. Write f for
F+n+4*m+2 and l for m*n+m. The remaining areas are consecutive.

* Register 218 points at f, the n integer coefficients in column order.
* Registers 219 and 232 point at f+n and f+n+4*l+1. Each side contains
  2*l header-stripped canonical words, l scoring words, l Gram words,
  and one positive denominator.
* The rank-free image returns at f+n+8*l+2. The cached image reuses l
  residual words and appends two caches of n*n+3*n+1 words each.
  Their pointers are 233 and 234. Only the cached image fills these caches.
* Registers 212 and 213 agree at the least clean frontier. The direct bank
  44 through 199, word 257, and all previously allocated high words survive.
  No spill or width bound is needed for the trial words 150 through 157.

`sampled_stage` and `cached_stage` give the direct four-port contracts.
`release` includes the joint cache law and the semantic two-list continuation.
`positions` derives the ports at the trial gate and charges the computation to
the original input length. `at_gate` places it before an arbitrary continuation.
`Execution.resident_trial` interprets the two pending list calls when the
controller has selected its scale and margin pairs. `Execution.warm_from_words`
specializes this to the cold, hot and margin pairs at 152, 154 and 156.
`second_call` isolates the exact high slices and three pointers sufficient
to recover the second instance, its cache, and the search shift. The forest
and search are continuations outside this image.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open FlagImage (Stage)
open Spec (Coeff)

variable {m n p F : ℕ} {B : Basis m n} {t : Fin m → ℚ} {x : State} {P : Program}

/-- Rank-free setup for all rectangular dimensions. Every supported exit
contains both physical cleared instances and the same decoded shift. -/
theorem sampled_stage (entry : Entry p F B t x.mem) (live : x.halted = false)
    (here : Guest.Placed P x.pc (sampledCode x.pc)) :
    let b := (cvpBits B t).length
    ∃ μ, Execution false P x p F b B t μ ∧
      Stage P x (price false F m n b x.pc) (Draw.fairBits n) (Ready false x p F b B t) μ ∧
      μ.map (fun e => inspect e.state.mem m n) = (Draw.fairBits n).map (expected B t) := by
  obtain ⟨μ,h⟩ := execute (c := false) entry (by simp) live (P := P) here
  exact ⟨μ,h,h.ready entry (WarmTargets.field_widths B t) (by simp),h.joint⟩

/-- The full image adds only the column independence hypothesis. -/
theorem cached_stage (entry : Entry p F B t x.mem) (rank : LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : Guest.Placed P x.pc (code x.pc)) :
    let b := (cvpBits B t).length
    ∃ μ, Execution true P x p F b B t μ ∧
      Stage P x (price true F m n b x.pc) (Draw.fairBits n) (Ready true x p F b B t) μ := by
  obtain ⟨μ,h⟩ := execute (c := true) entry (fun _ => rank) live (P := P) here
  exact ⟨μ,h,h.ready entry (WarmTargets.field_widths B t) (fun _ => rank)⟩

/-- The entire public hypothesis list and joint result, with arbitrary host
placement, itemized branch prices, and a continuation using only read-back
basis, targets and tag. The old high region can contain any other live data. -/
theorem release (base : x.mem 239 = (p : ℤ)) (cols : x.mem 240 = (n : ℤ))
    (rows : x.mem 241 = (m : ℤ)) (free : x.mem 212 = (F : ℤ))
    (high : 265 ≤ p) (room : p + 2*m*(n+1) ≤ F)
    (wire : WordsAt x.mem p (CVPRelease.Input.fields B t)) (clean : Guest.Clean F x.mem)
    (rank : LinearIndependent ℚ B.col) (live : x.halted = false)
    (here : Guest.Placed P x.pc (code x.pc)) :
    let b := (cvpBits B t).length
    ∃ μ, Execution true P x p F b B t μ ∧
      Stage P x (price true F m n b x.pc) (Draw.fairBits n) (Ready true x p F b B t) μ ∧
      (∃ a, ∀ e ∈ μ.support, ∃ v op,
        Receipt true P x a p F b B t e.value e.state e.ticks v op) ∧
      μ.map (fun e => (inspect e.state.mem m n, cacheView e.state.mem (e.state.mem 233).toNat n,
        cacheView e.state.mem (e.state.mem 234).toNat n)) =
        (Draw.fairBits n).map (fun w => (expected B t w, LevelReuse.prepare B (queries B t w).1,
          LevelReuse.prepare B (queries B t w).2)) ∧
      ∀ (u v : ℚ) (moves : List (Coeff n)) (sch : CVP.Parameters.Schedule)
          (search : Warm.Search n PMF),
        (μ.bind fun e => WarmClear.builders e.state.mem (e.state.mem 218).toNat m n
          u v moves RecPlan.fair sch search) = Warm.trial B t u v moves RecPlan.fair sch search := by
  have e : Entry p F B t x.mem := ⟨⟨base,cols,rows,free⟩,high,room,wire,clean⟩
  obtain ⟨μ,h,stage⟩ := cached_stage e rank live here
  exact ⟨μ,h,stage,h.receipts e,h.joint_caches,h.trial⟩

#print axioms startOps
#print axioms targetOps
#print axioms allocateOps
#print axioms allocate
#print axioms spanOps
#print axioms sideOps
#print axioms cacheOps
#print axioms describe
#print axioms prelude
#print axioms head
#print axioms restoreOps
#print axioms movementOps
#print axioms restore
#print axioms body
#print axioms extra
#print axioms suffix
#print axioms programText
#print axioms text
#print axioms sampled
#print axioms code
#print axioms sampledCode
#print axioms followedBy

#print axioms prelude_runs
#print axioms breakpoints
#print axioms targets_runs
#print axioms suffix_runs
#print axioms joint_prefix
#print axioms Trace.library
#print axioms Trace.receipt
#print axioms Execution.resume
#print axioms Execution.ready
#print axioms Execution.resident_trial
#print axioms Execution.warm_from_words
#print axioms Execution.row_mass
#print axioms Execution.memory_mass
#print axioms second_call
#print axioms Output.common
#print axioms Output.recover
#print axioms Returned.clean_iff
#print axioms price_bound
#print axioms dirty_stage
#print axioms sampled_stage
#print axioms cached_stage
#print axioms release
#print axioms controller
#print axioms positions
#print axioms rate
#print axioms at_gate
#print axioms Boundary.empty
#print axioms Boundary.no_rows
#print axioms Boundary.no_columns
#print axioms Boundary.signed_coin
#print axioms Boundary.rectangle

end CVPRelease.HotSetup
