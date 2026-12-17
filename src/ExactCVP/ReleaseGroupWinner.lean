import ExactCVP.ReleaseOnlineKeys
import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseGroupWinnerTests

/-!
# Returning group tail for a present rectangle result

The fixed text has 65 commands. Eight prepare the score registers,
48 form the existing optional update, three save the cache, and six
advance the group and restore its arguments. Only the standalone
`program` adds a halt. In a host the return PC is the first instruction
after `code`, leaving the decision to loop to that host.

* `Args` describes the new resident row, the canonical cleared input
  and the caller's control words. All four read-only arrays may overlap.
* `Incumbent` retains the address. `Invariant` hides it for a caller
  carrying an optional coefficient vector. Use `empty_iff`, `present_iff`
  and `Invariant.keep` when preparing the next rectangle.
* `release` combines the library contract and the physical run.
  `Post.witness` exposes the winning occurrence, stored key and widths.
  `Paid.unchanged_at` and `Paid.indirect_safe` apply to every prefix.
* `step` and `stage` expose the same update to deterministic and
  probabilistic callers. `fee_polynomial` bounds the charge, with a
  single counter width for the traversal.
-/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff)
open ScoreFold (Reply value)

variable {m n w F L p q r j i v : ℕ} {c : Schedule} {B : Basis m n} {t : Fin m → ℚ}
  {y : Coeff n} {old : Reply n} {a : Option (Coeff n)} {P : Program} {s : State}

theorem program_length : program.length = 66 := by
  rw [program,List.length_append,code_length]
  rfl

/-- The host contains the complete score call at exactly the address
following the eight header instructions. -/
theorem update_at {pc : ℕ} (here : At P pc (code pc)) :
    At P (pc+8) (ScoreFold.updateProgram (pc+8)) :=
  here.first.second

/-- Full contract at an arbitrary live entry. Any upper bound on the
return PC may be used for pricing. `placed_here` uses the return PC itself. -/
theorem release (h : Args c F w p q v j i B t (r,y) s.mem)
    (inc : Incumbent F w B t old s.mem) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (limit : s.pc+65 ≤ L) :
    Runs (window c F w m n v (j+i+1)) text s.mem (ticks m old (r,y)) writes
      (Post c F w p q v j i B t old (r,y) s.mem) ∧
    PrefixIn text s.mem (ticks m old (r,y)) writes ∧
    ∃ b, Paid c F L w m n v (j+i+1) P s b (ticks m old (r,y)) (accesses p q B t old (r,y)) ∧
      FlagImage.Local P s b (fee c F L w m n v (j+i+1)) ∧
      Post c F w p q v j i B t old (r,y) s.mem b.mem ∧
      value (read n b.mem) = OnlineLimit.improve B t (value old) (some y) ∧
      Invariant F w B t (OnlineLimit.improve B t (value old) (some y)) b.mem := by
  obtain ⟨runs,pre,_⟩ := contract h inc
  obtain ⟨b,exec,out⟩ := placed h inc live here limit
  exact ⟨runs,pre,b,exec,exec.asLocal,out,out.improve,out.invariant⟩

/-- Optional-value interface for repeated calls. A caller can start with
three zero words and reuse exactly the same predicate on return. -/
theorem step (h : Args c F w p q v j i B t (r,y) s.mem)
    (prev : Invariant F w B t a s.mem) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (limit : s.pc+65 ≤ L) :
    ∃ b, FlagImage.Local P s b (fee c F L w m n v (j+i+1)) ∧ b.pc = s.pc+65 ∧
      Post c F w p q v j i B t (read n s.mem) (r,y) s.mem b.mem ∧
      Invariant F w B t (OnlineLimit.improve B t a (some y)) b.mem := by
  obtain ⟨o,inc,rfl⟩ := prev
  obtain ⟨b,exec,out⟩ := placed h inc live here limit
  rw [inc.read_eq]
  exact ⟨b,exec.asLocal,exec.next,out,out.invariant⟩

/-- A deterministic continuation suitable for composition with a sampled
rectangle. The value in the stage law is the online winner. -/
theorem stage (h : Args c F w p q v j i B t (r,y) s.mem)
    (prev : Invariant F w B t a s.mem) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) (limit : s.pc+65 ≤ L) :
    ∃ μ, FlagImage.Stage P s (fee c F L w m n v (j+i+1))
      (PMF.pure (OnlineLimit.improve B t a (some y)))
      (fun ans b => b.pc = s.pc+65 ∧ b.halted = false ∧
        Post c F w p q v j i B t (read n s.mem) (r,y) s.mem b.mem ∧
        Invariant F w B t ans b.mem) μ := by
  obtain ⟨b,run,pc,out,next⟩ := step h prev live here limit
  exact FlagImage.Stage.point run _ ⟨pc,run.live,out,next⟩

#print axioms headerOps
#print axioms saveOps
#print axioms finishOps
#print axioms text
#print axioms code
#print axioms program
#print axioms clean
#print axioms text_size
#print axioms code_length
#print axioms program_length
#print axioms program_at
#print axioms update_at
#print axioms space
#print axioms high
#print axioms bank
#print axioms ticks_empty
#print axioms ticks_present
#print axioms Resident.located
#print axioms Resident.frame
#print axioms Incumbent.keep
#print axioms Data.room
#print axioms Args.control
#print axioms release
#print axioms step
#print axioms stage
#print axioms closed
#print axioms fee_polynomial
#print axioms no_move
#print axioms Test.equal_score
#print axioms Test.empty
#print axioms Test.better

end CVPRelease.GroupWinner
