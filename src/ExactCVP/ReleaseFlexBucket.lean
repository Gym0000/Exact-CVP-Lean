import ExactCVP.ReleaseBucketOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseFlexBucketTest

/-!
# Flexible resident bucket worker

The program is precisely the 258 instructions of `Pilot.R.workText` at
the caller's PC. The caller supplies descriptor registers 201 through 213
and three tagged arrays. See `loaded_iff` for the explicit entry equations.
The matrix starts at p, the offset follows it, and the parity records come
last. No header, quota bits, padding or initial scratch values are needed.

* `contract` gives the library run and an exact length witness for its
  prefix, frame and postcondition. `Bounds` includes the full count bound,
  payload capacity and write set size.
* `placed` exposes the deterministic return, cost and ordered readback.
  `paid` packages the same conclusions with the library's original
  instruction bounds. `Paid.no_spill` applies to actual write targets.
* `Result` gives the header, raw ID list and mapped row sequence.
  `Result.material_words` and `Result.gather_input` connect the two-word
  layout to the next pass. `Result.equality` and `Paid.rejection` give the
  two sides of the cutoff.
* `price` is a polynomial in rank and four binary logarithms. The linear
  factor in `bitCost` uses the number of emitted pairs, zero on rejection.
-/

namespace CVPRelease.FlexBucket

open CVP.Recombination (Draw)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot

variable {n k p Q : ℕ} {φ : Draw k n} {xs : List (Coeff n)} {m : Memory}
  {P : Program} {t : State}

/-- A composable worker contract. The prefix length is the actual number
of instructions executed by this call, bounded above by the pilot budget. -/
theorem contract (hu : 0 < xs.length) (hk : k = Nat.log 2 xs.length) (hp : 258 ≤ p)
    (d : (request p Q φ xs).Loaded m) :
    let I := request p Q φ xs
    let cap := R.coreSteps xs.length n k (emitted Q φ xs)
    Bounds p Q φ xs ∧
    Runs I.win R.workText m cap I.Writes (Result p Q φ xs) ∧
    ∃ b z, b ≤ cap ∧ Steps I.win R.workText m z b ∧ PrefixIn R.workText m b I.Writes ∧
      SameOutside I.Writes m z ∧ Result p Q φ xs z ∧ Preserved p Q φ xs m z := by
  have path := resident hu hk hp d
  refine ⟨bounds hu hk hp, path, ?_⟩
  obtain ⟨z,b,steps,le,res,fr,pre⟩ := path
  exact ⟨b,z,le,steps,pre,fr,res,preserved hp d fr⟩

/-- Specialize the same run to any live caller containing the relocated
fragment. The final PC is the next instruction of that caller. -/
theorem placed (hu : 0 < xs.length) (hk : k = Nat.log 2 xs.length) (hp : 258 ≤ p)
    (d : (request p Q φ xs).Loaded t.mem) (live : t.halted = false)
    (code : At P t.pc (program t.pc)) :
    let I := request p Q φ xs
    let e := emitted Q φ xs
    let K := (TileRows.hashPairs φ xs).length
    ∃ b v, Paid p Q φ xs P t v b ∧
      b ≤ 200 * ((xs.length + e + 1) * (n+1) * (k+1)) ∧
      run P b t = PMF.pure v ∧ v.halted = false ∧ v.pc = t.pc + 258 ∧
      v.time ≤ t.time + (xs.length + e + 1) *
        price n (Nat.log 2 xs.length) (Nat.log 2 p) (Nat.log 2 Q) (Nat.log 2 t.pc) ∧
      v.mem 213 = (I.out : ℤ) ∧ v.mem 214 = (K : ℤ) ∧
      v.mem 215 = (if K ≤ Q then 1 else 0) ∧ overflow v.mem = decide (Q < K) ∧
      R.Check.readWords v.mem = (decide (K ≤ Q), K, (selected Q φ xs).map R.Check.positions) ∧
      R.Check.readPayload xs.get v.mem = (if K ≤ Q then TileRows.hashPairs φ xs else []) ∧
      LabelMaterial.IdsAt v.mem I.out (pairedIDs Q φ xs) ∧
      PrefixBounds P t b I.win.hi (I.win.env (t.pc+258)).width ∧
      WritePrefix P t b I.Writes ∧ SameOutside I.Writes t.mem v.mem ∧
      ∀ i ≤ b, ∀ y ∈ (run P i t).support, Preserved p Q φ xs t.mem y.mem := by
  obtain ⟨b,v,path⟩ := paid hu hk hp d live code
  have ret := path.returned
  have res := path.result
  exact ⟨b,v,path,path.bound.trans (steps_bound ⟨hu,hk⟩ _),ret.result,ret.live,ret.pc,
    path.time,res.answer.1,res.count,res.flag,res.exceeded,res.words,res.values,res.ids,
    ret.bounds,ret.writes,path.final.frame,path.pre⟩

#print axioms R.workText
#print axioms program
#print axioms clean
#print axioms contract
#print axioms paid
#print axioms placed
#print axioms Paid.no_spill
#print axioms Paid.rejection
#print axioms Result.equality
#print axioms Result.material_values
#print axioms Result.gather_input
#print axioms Test.accepted
#print axioms Test.rejected
#print axioms Test.zero_success
#print axioms Test.signed
#print axioms Test.large_words

end CVPRelease.FlexBucket
