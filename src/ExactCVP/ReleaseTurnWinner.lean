import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseOnlineLimit
import ExactCVP.ReleaseGroupWinner
import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTurnWinnerBoundary

/-!
# Outer trial winner on fixed LinftySVP code

All programs return live at caller-selected placements.

* `prologue` uses three constant writes, with charge 27. The empty
  representation is exactly three zeros in 169, 170 and 171.
* `release` takes the recovered instance in 165–168, a physical candidate
  pointer in 217, and frontier in 225. Ten register instructions prepare
  the unmodified score fold. Five commit the result, set 212 and restore
  the signed caller word in 220 from 209. The fallthrough PC is entry + 63.
  The writes of every prefix include at most the 27 cells in `writes`.
* `from_memory` derives its price from the actual canonical inputs and
  rows. `placed` and `step` accept uniform upper bounds across many sites.
  No instruction needs a preinitialized workspace.
* `History.first_index` identifies the earliest physical minimizer.
  `begin_scan`, `Account.visit` and `Account.finish` track the cumulative
  charge, with caller time between updates recorded separately.
* `finish` uses two register instructions to publish the winning row
  and destination to SearchFork. `single` proves the combined execution
  for one resident row, from a dirty cache to the transport interface.
* `Driver.grid` composes these fragments with supplied trial stages,
  recovery and exit routing. It uses the explicit zero action of
  `GridOrder.turns` to justify the nonempty FINISH call.
-/

namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Program State bits run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff)
open ScoreFold (Row Reply value)
open FlagImage (Local)

variable {m n F L w d p q r k : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {s b : State} {y : Coeff n} {a : Option (Coeff n)}

/-- During scoring, 220 can hold a temporary value. Every other protected
cell is unchanged at every prefix, including the compiler-adjacent 257. -/
theorem prefix_preserved {log : Edge.Log} (paid : Paid F L w d m n P s b k log)
    {j : ℕ} {u : State} (le : j ≤ k) (hu : u ∈ (run P j s).support) :
    (∀ i, 100 ≤ i → i < 200 → (i < 169 ∨ 171 < i) → u.mem i = s.mem i) ∧
    (∀ i, 221 ≤ i → i < 256 → u.mem i = s.mem i) ∧
    (∀ i, 257 ≤ i → u.mem i = s.mem i) := by
  have frame := paid.frame j le u hu
  exact ⟨bank frame,upper frame,high frame⟩

/-- Main optional-value interface. The result combines the library
contract, the placed deterministic execution and an immediately reusable
cache. Only the width of 220 and the actual return PC are used in addition
to the data and layout parameters. -/
theorem release (h : Args F w p q B t (r,y) s.mem) (prev : Invariant F w B t a s.mem)
    (live : s.halted = false) (here : At P s.pc (code s.pc)) :
    let old := read n s.mem
    let d := bits (s.mem 220)
    let k := ticks m old (r,y)
    Runs (window F w d m n) text s.mem k writes (Post F w p q B t old (r,y) s.mem) ∧
    PrefixIn text s.mem k writes ∧
    ∃ b, Paid F (s.pc+63) w d m n P s b k (accesses p q B t old (r,y)) ∧
      Local P s b (fee F (s.pc+63) w d m n) ∧
      Post F w p q B t old (r,y) s.mem b.mem ∧
      SameOutside (writes.erase 220) s.mem b.mem ∧
      b.mem 212 = (F : ℤ) ∧ b.mem 220 = s.mem 220 ∧
      value (read n b.mem) = OnlineLimit.improve B t a (some y) ∧
      Invariant F w B t (OnlineLimit.improve B t a (some y)) b.mem := by
  obtain ⟨old,inc,rfl⟩ := prev
  rw [inc.read_eq]
  obtain ⟨runs,pre,_⟩ := contract h inc le_rfl
  obtain ⟨b,paid,mv,out⟩ := placed_here h inc live here
  exact ⟨runs,pre,b,paid,mv,out,out.finalFrame,out.frontier,out.restore,out.improve,out.invariant⟩

#print axioms initOps
#print axioms headerOps
#print axioms commitOps
#print axioms finishOps
#print axioms initText
#print axioms initCode
#print axioms text
#print axioms code
#print axioms finishText
#print axioms finishCode
#print axioms singleText
#print axioms singleCode
#print axioms clean
#print axioms init_length
#print axioms code_length
#print axioms finish_length
#print axioms placement
#print axioms update_at
#print axioms space
#print axioms bank
#print axioms upper
#print axioms high
#print axioms ticks_empty
#print axioms ticks_present
#print axioms Incumbent.empty
#print axioms Incumbent.present
#print axioms Incumbent.keep
#print axioms Invariant.read_eq
#print axioms Data.room
#print axioms preserve_row
#print axioms header_exact
#print axioms commit_exact
#print axioms run_exact
#print axioms contract
#print axioms placed
#print axioms release
#print axioms prefix_preserved
#print axioms Post.preserved
#print axioms Post.saved_width
#print axioms Post.revisit
#print axioms Post.read_eq
#print axioms Post.invariant
#print axioms Post.witness
#print axioms Post.retain
#print axioms Post.replace
#print axioms accesses_allowed
#print axioms indirect_safe
#print axioms rowBits_le
#print axioms dataBits_le
#print axioms from_memory
#print axioms fee_polynomial
#print axioms wire_polynomial
#print axioms step
#print axioms stage
#print axioms init_safe
#print axioms init_exact
#print axioms Initialized.empty
#print axioms Initialized.change
#print axioms prologue
#print axioms Sent.change
#print axioms Sent.resident
#print axioms finish_safe
#print axioms finish_exact
#print axioms finish
#print axioms single
#print axioms Post.snoc
#print axioms History.invariant
#print axioms History.recover
#print axioms History.first_index
#print axioms History.visit
#print axioms price_mono
#print axioms begin_scan
#print axioms Account.visit
#print axioms Account.finish
#print axioms scanFee_polynomial
#print axioms stay
#print axioms raise_credit
#print axioms grid_law
#print axioms Driver.collect
#print axioms Driver.handoff
#print axioms Driver.grid
#print axioms Driver.total_bound
#print axioms Test.signed_tie
#print axioms Test.better
#print axioms Test.zero_key
#print axioms Test.dirty_single
#print axioms Test.no_rows
#print axioms Test.no_columns
#print axioms Test.same_pointer
#print axioms Test.shared_endpoint
#print axioms Test.back_to_back

end CVPRelease.TurnWinner
