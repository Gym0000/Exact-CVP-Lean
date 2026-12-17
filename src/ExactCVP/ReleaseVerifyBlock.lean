import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseVerifyBlockBoundary

/-!
# Fixed verification hardware for the AVW block search

* `text` and `code` are the returning named text and its placement. The only
  entry test reads 246. An abort writes zero to 250 and transfers to the
  continuation in four ticks. A supplied natural in 245 takes 29 ticks.
* `verify_runs` and `verify_block` use the resident high-memory ABI. The
  low-address variant `supplied_runs` requires only that the three selected
  cells avoid 20–25 and 251–253. `abort_placed` needs just the zero flag,
  liveness and placement. No output or temporary needs initialization.
* `Return.at_tick`, `Return.indirect_safe` and `singleton_access` describe the
  real instruction stream. `Return.clock` gives exact charging. `time_eq`
  gives the uniform bound as a polynomial in word and address bits.
* `adaptive_leaf` applies to every decision transcript and charges an
  `Adaptive.Move` with the same budget for success, mismatch and abort.
  A verified candidate need not be minimal. `Return.signed_minimum` gives
  the first optimal coordinate when the search supplied the true minimum.
* `Boundary` checks arbitrary initial output words and scratch, an asymmetric
  CA table, singleton inputs and the immediately destructive continuation.
-/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N base : ℕ} {hN : 0 < N} {x : Block N} {r : Option ℕ}
  {H : Program} {s t : State} {W : Window}

/-- Exact clock equations for the very same endpoint as the output.
The block charge is the sum of machine instruction costs, threading the
memory through the 28 straight-line operations of the supplied arm. -/
theorem Return.clock (ret : Return W hN base x r H s t)
    (supply : Supply s.mem r) (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    t.time = s.time + match r with
      | none => abortTime s.pc
      | some _ => 10 + addressBits (s.pc+4) + Clear.blockCharge candidateOps s.mem := by
  cases r with
  | none =>
    obtain ⟨z, path, _⟩ := abort_placed N supply live here
    have member : t ∈ (run H 4 s).support := ret.member
    rw [path.run_eq, PMF.mem_support_pure_iff] at member
    subst t
    exact path.time
  | some a => exact ret.candidate_time supply.1 live here

/-- With the exact minimum at the input, the live physical result is the
canonical signed optimum, including the label tie break. -/
theorem Return.signed_minimum {A B C : CVP.Checks.AVW.HighBits.Edge N}
    (ret : Return W hN base (encode A B C) (some (minimum (encode A B C) 0)) H s t) :
    let p := decode hN (minimum (encode A B C) 0)
    Walk.First A B C p ∧ BlockABI.Result t.mem (some p) ∧ observe N t.mem = some p := by
  intro p
  obtain ⟨q, accepted, best⟩ := recover hN A B C
  have eq : q = p := (Walk.first_iff_decode hN A B C q).mp best
  rw [eq] at accepted best
  exact ⟨best, accepted ▸ ret.result, ret.ordinary.trans accepted⟩

/-- Complete ABI at any live site. The code, write set and continuation
offset are independent of the window, candidate, flag and block. The clock
bound uses the actual absolute end PC. The same result is available to
both the ABI reader and the ordinary-function reader. -/
theorem verify_block (hN : 0 < N) (high : 256 < base)
    (dim : s.mem 210 = (N : ℤ)) (ptr : s.mem 212 = (base : ℤ))
    (encoded : BlockABI.Encoded s.mem base x) (supply : Supply s.mem r)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    let w := window base N (width x r)
    let answer := verify hN x r
    Runs w text s.mem (ticks r) writes (fun m => BlockABI.Result m answer) ∧
    ∃ t, Return w hN base x r H s t ∧ Adaptive.Move H writes (cap w (s.pc+32)) s t
        ⟨ticks r, t.time - s.time⟩ ∧
      t.pc = s.pc + 32 ∧ t.halted = false ∧ run H (ticks r) s = PMF.pure t ∧
      BlockABI.Result t.mem answer ∧ BlockABI.observe N t.mem = answer ∧
      observe N t.mem = answer ∧ t.time ≤ s.time + time w (s.pc+32) ∧
      PrefixIn text s.mem (ticks r) writes ∧ SameOutside writes s.mem t.mem ∧
      (∀ j ≤ ticks r, ∀ z ∈ (run H j s).support,
        SameOutside writes s.mem z.mem ∧ Input z.mem base x r) ∧
      ∀ fuel ≥ ticks r, run H fuel s = run H (fuel - ticks r) t := by
  have input : Input s.mem base x r := ⟨dim, ptr, encoded, supply⟩
  obtain ⟨z, ret, physical, read, cost, kept⟩ := verify_placed hN high input live here
  exact ⟨(verify_runs hN high input).result (fun _ _ post => post.1), z, ret, ret.move le_rfl,
    ret.pc, ret.live, physical, ret.result, read, ret.ordinary, cost, ret.footprint, ret.frame,
    fun j hj y hy => ⟨ret.frame_at hj hy, kept j hj y hy⟩, ret.resume⟩

#print axioms text
#print axioms code
#print axioms candidateOps
#print axioms abortCode
#print axioms observe
#print axioms width
#print axioms window
#print axioms ticks
#print axioms time
#print axioms cap
#print axioms abortTime
#print axioms schedule
#print axioms event
#print axioms Boundary.program
#print axioms observe_eq
#print axioms observe_result
#print axioms clean
#print axioms code_eq
#print axioms verify_runs
#print axioms supplied_runs
#print axioms verify_placed
#print axioms abort_placed
#print axioms abort_addresses
#print axioms Return.indirect_safe
#print axioms singleton_access
#print axioms Return.clock
#print axioms Return.signed_minimum
#print axioms adaptive_leaf
#print axioms Boundary.singleton_cases
#print axioms Boundary.skew_cases
#print axioms verify_block

end CVPRelease.VerifyBlock
