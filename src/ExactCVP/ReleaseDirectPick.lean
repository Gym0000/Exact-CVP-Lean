import ExactCVP.ReleaseSparsePairs
import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseDirectPickSuffix
import ExactCVP.ReleaseDirectPickColdTest

/-!
# Charged direct selection from the cold list

The 145-instruction picker is a fixed returning text at any live PC.
The register arguments are 41 (count), 218 (row base), 248 (clean frontier),
165 and 166 (dimensions), and 167 and 168 (cleared matrix and target).
The three signed arrays may appear in any order and may overlap. The
258-based input theorem includes the 265-based calling convention.

The singleton second table and shift share the first n clean words.
The high writes are confined to the following u*n sums, u scores and n
answer words. The output pointer 217 addresses a copy of the first minimum
or a zero row on an empty list. Register 225 is the next clean frontier.
The count survives in 215. The search overwrites register 41.

* `minimum` exposes the exact steps, prefix writes, physical result, space
  and logarithmic clock price in the caller's program.
* `list_execute` retains the missing address and frame facts at the actual
  return of ListFuel. `direct_execute` uses the preserved instance bank.
* `cold_minimum` includes the five-instruction caller that refreshes that
  bank from 120 through 123. Its budget is fixed before list execution.
  `Chain.suffix_run` certifies the whole 150-instruction suffix in one window.
* `Test.signed_tie`, `Test.empty`, `Test.zero_stride` and `Test.cold_single`
  exercise the physical and library interfaces.
-/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ} {s z : State} {plan : Plan}

variable {D : Site} {xs : List (Coeff n)}

/-- Complete picker contract, priced by the resident signed words. Every
prefix, including both endpoints, preserves 140 through 199, 257, all
high inputs, the shared zero row and the new clean tail. -/
theorem minimum (h : Input D A t xs s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (program s.pc)) :
    let u := xs.length
    let w := dataWidth D m n u s.mem
    let E := writes D u n
    let k := ticks u m n
    let cost := price D u m n w s.pc
    ∃ z, Placed D A t xs w H s z ∧
      Runs (window D u m n w) text s.mem k E (fun v => v = z.mem ∧ Result D A t xs v) ∧
      PrefixIn text s.mem k E ∧ SameOutside E s.mem z.mem ∧
      run H k s = PMF.pure z ∧ z.pc = s.pc+145 ∧ z.halted = false ∧
      k ≤ (u+1)*(80*(m+1)*(n+1)) ∧ z.time ≤ s.time+cost ∧
      z.mem 217 = ((D.free+n+u*n+u:ℕ):ℤ) ∧
      RowAt z.mem (z.mem 217).toNat (CleanList.choose A t xs) ∧
      z.mem 225 = ((D.free+(u*n+u+2*n):ℕ):ℤ) ∧ Guest.Clean (z.mem 225).toNat z.mem ∧
      E.card = 49+(u*n+u+n) ∧
      ∀ j ≤ k, ∀ v ∈ (run H j s).support, Protected D u n s.mem v.mem ∧
        v.time ≤ s.time+cost ∧ v.peak ≤ baseline s + 2*cost ∧
        (changed s.mem v.mem).card ≤ 49+(u*n+u+n) := by
  intro u w E k cost
  obtain ⟨z,r⟩ := execute h live here
  refine ⟨z,r,r.library.1,r.library.2,r.exactRun.frame,r.paid.run_eq,r.paid.next,r.paid.live,
    rate ..,r.time,r.result.winner,r.result.answer,?_,r.result.clean,space h.bounds,?_⟩
  · rw [r.result.next,(growth ..).1]
  · intro j hj v hv
    obtain ⟨time,peak,_,count,fr⟩ := r.sparse hj hv
    exact ⟨fr,time,peak,count⟩

/-- From the unmodified ListFuel entry assumptions through the returned
list to the exact signed coefficient of CleanList.solve. No nearest-point
or success hypothesis is needed for this equality. -/
theorem cold_minimum (h : ListFuel.Start plan A t us raw p a d x y b q s)
    (here : Guest.Placed H s.pc (cold s.pc)) :
    let site := returned plan A t us raw a d x y b q
    let out := output A t us raw a d x y b q
    let limit := coldBudget plan A t us raw p a d x y b q s.pc
    let E := suffixWrites site out.length n
    let K := 5 + ticks out.length m n
    let W := window site out.length m n (digits plan A t us raw d x y)
    let pre := ListFuel.price plan A t us raw p a d x y b q s.pc
    ∃ v e z, Chain plan site A t out (digits plan A t us raw d x y) pre 5 H s v e z ∧
      Local H s z limit ∧ z.pc = s.pc+940 ∧ baseline z ≤ baseline s + 2*limit ∧
      (∃ j ≤ pre, run H j s = PMF.pure v ∧ run H (j+5) s = PMF.pure e ∧
        run H (j+5+ticks out.length m n) s = PMF.pure z) ∧
      run H K v = PMF.pure z ∧
      Runs W suffix v.mem K E (fun a => a = z.mem ∧ Result site A t out a) ∧
      PrefixIn suffix v.mem K E ∧ SameOutside E v.mem z.mem ∧
      v.mem 41 = (out.length:ℤ) ∧ v.mem 218 = (site.rows:ℤ) ∧ v.mem 248 = (site.free:ℤ) ∧
      TrimRAM.readRows n v.mem = out ∧ TableAt z.mem site.rows out.get ∧
      z.mem 257 = s.mem 257 ∧ FlagBank.Before plan.free s.mem z.mem ∧
      z.mem 215 = v.mem 41 ∧ z.mem 217 = ((site.free+n+out.length*n+out.length:ℕ):ℤ) ∧
      RowAt z.mem (z.mem 217).toNat (CleanList.solve A t ((x:ℚ)/y) ((b:ℚ)/q) d a us raw) ∧
      z.mem 225 = (finish site out.length n:ℤ) ∧ Guest.Clean (z.mem 225).toNat z.mem ∧
      (0 < out.length → SparsePairs.First (bases site out.length n) A t out z.mem) ∧
      (out.length = 0 → RowAt z.mem (z.mem 217).toNat (0 : Coeff n)) := by
  intro site out limit E K W pre
  obtain ⟨v,e,z,r,act,pc⟩ := cold_execute h here
  have paid := local_mono act (cold_bound plan A t us raw p a d x y b q s.pc)
  have list := r.returnedList
  obtain ⟨law,_,lib,written,fr,_⟩ := r.suffix_run (ready h r.original list).src
  have answer := r.pick.result
  have row := answer.answer
  rw [choose_output] at row
  exact ⟨v,e,z,r,paid,pc,local_space paid,r.path,law,lib,written,fr,
    list.count,list.source,list.free,list.decoded,
    answer.rows,r.preserved.2.1,r.preserved.2.2.1,r.physical.1,answer.winner,row,answer.next,
    answer.clean,answer.first,fun empty => (answer.empty empty).1⟩

#print axioms text
#print axioms program
#print axioms refresh
#print axioms direct
#print axioms cold
#print axioms suffix
#print axioms Chain.suffix_run
#print axioms clean
#print axioms contract
#print axioms placed
#print axioms minimum
#print axioms list_execute
#print axioms direct_execute
#print axioms cold_minimum
#print axioms Test.signed_tie
#print axioms Test.empty
#print axioms Test.zero_stride
#print axioms Test.cold_single

end CVPRelease.DirectPick
