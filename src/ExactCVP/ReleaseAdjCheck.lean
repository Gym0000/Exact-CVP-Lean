import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseAdjCheckAccess
import ExactCVP.ReleaseAdjCheckDecision
import ExactCVP.ReleaseAdjCheckTests

/-!
# Paid validation of the current greedy basis

* `ratio` and `compare_iff` remove the common positive scale from adjacent
  squared lengths. `scan_checked` identifies the integer scan with `Tiny.checked`.
* `release` runs the fixed 30-instruction text at any live placement.
  The two inputs in 210 and 211 are the rank and the materialized cache base.
  The result in 220 is one for acceptance and zero for rejection. On rejection,
  30 identifies the right column of the last violation.
* `Execution` includes the exact deterministic return, the compositional
  judgment, the write prefix, the frame, bounds on operands and time,
  and the preserved input at every prefix. The fee pays for 17*n+12 ticks.
  The read trace contains two loads per row, even after a failure.
* `greedy` and `greedy_return` apply to arbitrary preliminary tapes.
  `Output.decision` relates the physical flag to both mixed-radix branches.
-/

namespace CVPRelease.AdjCheck

open Spec (Basis)
open GramCore (Data Column)
open GramRebase (Represents cache)
open CacheRAM (Materialized cells)
open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {m n a : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
  {A : Basis m n} {t : Fin m → ℚ} {P : Program} {z v : State}

/-- Main interface. All charges and memory facts refer to one invocation
in the caller. The data width is derived from the resident arrays. -/
theorem release (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (high : 257 ≤ a) (count : z.mem 210 = (n : ℤ)) (base : z.mem 211 = (a : ℤ))
    (resident : Materialized a (cache D X y) z.mem)
    (live : z.halted = false) (here : At P z.pc (program z.pc)) :
    let C := cache D X y
    let w := cacheBits C
    Runs (window a n w) text z.mem (ticks n) writes (Output a C A) ∧
    PrefixIn text z.mem (ticks n) writes ∧
    Chunks.Follows P z (accessLog a C) ∧
    ∃ v, Execution a C A P z v ∧ run P (ticks n) z = PMF.pure v ∧
      v.pc = z.pc+30 ∧ v.halted = false ∧
      v.mem 220 = ((Tiny.checked (Tiny.table A)).toNat : ℤ) ∧
      SameOutside writes z.mem v.mem ∧
      PrefixBounds P z (ticks n) (a+cells n) (operandBudget a n w z.pc) ∧
      v.time ≤ z.time + fee a n w z.pc ∧
      ∀ U, Decision (Tiny.Request.mk A t U) v.mem := by
  have h : Input a (cache D X y) z.mem := ⟨count,base,resident⟩
  obtain ⟨v,done⟩ := placed rep full high h live here
  exact ⟨done.runs,done.prefixIn,accesses high h P z rfl live here,v,done,done.deterministic,
    done.next,done.live,done.result.flag,done.frame,done.operands,done.time,done.result.decision t⟩

/-- Every reachable return after replay has the specified decision.
In particular, even if the guest's answers were wrong, an invalid pair
forces rejection and every returned coefficient vector is nearest. -/
theorem greedy_return (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (x : Greedy.Tapes n) (high : 257 ≤ a)
    (h : Input a (cache D (GramRebase.multiply X (Greedy.replay A x n).change) y) z.mem)
    (live : z.halted = false) (here : At P z.pc (program z.pc))
    (reached : v ∈ (run P (ticks n) z).support) :
    let r := Greedy.replay A x n
    let q := Tiny.Request.mk r.basis t r.change
    Outcome A t r v.mem ∧
    (v.mem 220 = 1 ↔ CVP.SmallRank.Adjacent r.basis) ∧
    (¬ CVP.SmallRank.Adjacent r.basis ↔ MixedRadix.evaluate q = none) ∧
    (∀ c, MixedRadix.evaluate q = some c → Spec.Nearest A t c) := by
  obtain ⟨u,done,out⟩ := greedy rep full x n high h live here
  rw [done.deterministic, PMF.mem_support_pure_iff] at reached
  subst v
  intro r q
  have same : MixedRadix.evaluate q = q.eval := out.decision.agrees
  refine ⟨out,done.result.accept,?_,fun c hc => out.exact c (same.symm.trans hc)⟩
  rw [same, ← out.decision.reject]
  exact done.result.reject.symm

#print axioms scan
#print axioms text
#print axioms program
#print axioms ticks
#print axioms ratio
#print axioms compare_iff
#print axioms scan_checked
#print axioms scan_exact
#print axioms checked_exact
#print axioms accesses
#print axioms placed
#print axioms Output.decision
#print axioms greedy
#print axioms release
#print axioms greedy_return
end CVPRelease.AdjCheck
