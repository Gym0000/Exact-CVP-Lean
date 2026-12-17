import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseMovesGrid
import ExactCVP.ReleaseMovesBudget
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseForestInput
import ExactCVP.ReleaseMoveCountBoundary

/-!
# Physical setup of the movement draw count

The fixed 155-instruction fragment reads the dimension-prefixed array
at register 209 and the schedule divisor in 214. The descriptor is built
from those fields. The physical scan computes the maximum and sum of
signed payload widths together. Two dimension counters complete the
canonical length. The final counters use halving and doubling, followed
by a fixed number of arithmetic instructions.

* Registers 230, 231 and 232 supply u, H and the remaining draw count
  to the upcoming dynamic MoveOne loop.
* Registers 233 through 238 retain the bin count, schedule factor,
  quotient, height bit length, encoded length and total payload width.
  Register 25 holds the entry maximum and 35 the payload sum without
  the dimension words.
* The write set consists of 20–30, 33–37, 210–213, 230–238 and control
  cell 256. There are no indirect stores. Scratch needs no initialization.
* `release` gives a single witness for all placements. `placed_moving`
  identifies the program for which the counters are computed. The setup
  returns before any random tape request or service call.
-/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (WriteBound dest charge tempBits operandBits)
open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open DenomRAM (addrLen addrLen_eq)

variable {P : Program} {x z v : State} {s u : Memory}
  {m n p j : ℕ} {A : Basis m n} {c : Schedule} {log : Log}

/-- All the auxiliary values can be read at the same return as the three
movement registers. Both the maximum and sum refer to physical words. -/
theorem Result.values (h : Result A c p s) :
    let u := Moves.gridExponent A
    let H := Moves.height A u
    let d := hot c n
    MoveOne u H (Moves.repetitions H d 4) s ∧
    s 25 = (entryBits A : ℤ) ∧ s 35 = (magnitude (fields A) : ℤ) ∧
    s 238 = (magnitude (Spec.basisFields A) : ℤ) ∧ s 237 = ((Spec.svpBits A).length : ℤ) ∧
    s 236 = (Moves.bits H : ℤ) ∧ s 235 = (d : ℤ) ∧
    s 234 = ((2^(132*d+1) : ℕ) : ℤ) ∧ s 233 = ((2^Moves.bits H : ℕ) : ℤ) :=
  ⟨h.moveOne, h.arithmetic.heights.width, h.sum, h.arithmetic.lengths.total,
    h.arithmetic.lengths.encoded, h.arithmetic.counts.digits, h.arithmetic.counts.depth,
    h.arithmetic.counts.multiplier, h.arithmetic.counts.bin⟩

/-- A direct composable contract for the consumer that only needs u, H and k. -/
theorem moveOne_run (high : 257 < p) (base : s 209 = (p : ℤ)) (divisor : s 214 = (c.q : ℤ))
    (data : WordsAt s p (Spec.basisFields A)) :
    let u := Moves.gridExponent A
    let H := Moves.height A u
    let k := Moves.repetitions H (hot c n) 4
    Runs (account A c p) text s (ticks m n (Spec.svpBits A).length) writes
      (fun v => MoveOne u H k v ∧ Input A c p v ∧ ∀ a, 240 ≤ a → a ≤ 255 → v a = s a) := by
  have path := runs high (show Input A c p s from ⟨base, divisor, data⟩)
  exact path.result fun _ fr out => ⟨out.moveOne, out.input, preserve fr⟩

/-- The return tick, memory and read log are shared by every live caller.
The size parameters in the bounds are derived entirely from the input.
The PC and base address enter the polynomials through their bit lengths. -/
theorem release (high : 257 < p) (base : s 209 = (p : ℤ)) (divisor : s 214 = (c.q : ℤ))
    (data : WordsAt s p (Spec.basisFields A)) :
    let w := (Spec.svpBits A).length
    let q := c.q.size
    let a := addrLen p
    let u := Moves.gridExponent A
    let H := Moves.height A u
    let k := Moves.repetitions H (hot c n) 4
    Runs (account A c p) text s (ticks m n w) writes (Result A c p) ∧
    ∃ v log, Certificate A c p s v log ∧ Steps (account A c p) text s v log.length ∧
      log.length ≤ ticks m n w ∧ PrefixIn text s log.length writes ∧ SameOutside writes s v ∧
      Input A c p v ∧ MoveOne u H k v ∧ log.filterMap id = schedule A p ∧
      ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (code x.pc) →
        ∃ z, z.mem = v ∧ Placed P x z A c p log ∧
          run P log.length x = PMF.pure z ∧ z.pc = x.pc+155 ∧ z.halted = false ∧
          WritePrefix P x log.length writes ∧ Chunks.Follows P x log ∧
          WriteBound P x log.length (tempBudget m n w q a) ∧
          z.time ≤ x.time + timeBudget m n w q a (addrLen x.pc) ∧
          z.peak ≤ max x.peak (space s + spaceBudget m n w q a) ∧
          (∀ j ≤ log.length, ∀ y ∈ (run P j x).support,
            SameOutside writes s y.mem ∧ Input A c p y.mem ∧
              ∀ i, 240 ≤ i → i ≤ 255 → y.mem i = s i) ∧
          ∀ fuel, run P (log.length+fuel) x = run P fuel z := by
  intro w q a u H k
  have h : Input A c p s := ⟨base, divisor, data⟩
  obtain ⟨v, log, cert⟩ := certificate high h
  refine ⟨runs high h, v, log, cert, cert.path.steps, cert.duration, cert.path.writes,
    cert.path.frame, cert.result.input, cert.result.moveOne, cert.order, ?_⟩
  rintro P x rfl live here
  obtain ⟨z, eq, call⟩ := cert.placed live here
  refine ⟨z, eq, call, call.law, call.pc, call.live, call.frame, call.accesses, call.words le_rfl,
    call.time_at le_rfl le_rfl call.member, call.peak_at le_rfl le_rfl call.member, ?_, call.resume⟩
  intro j le y hy
  obtain ⟨_, f, kept, bank, _⟩ := call.prefix_at le hy
  exact ⟨f, kept, bank⟩

/-- Direct specialization to the scheduled host at confidence parameter four.
This holds for every effect monad and service, without a correctness
assumption on its replies. -/
theorem placed_moving {M : Type → Type} [Monad M] (supply : RecPlan.SupplyBits M)
    (service : Spec.Basis m n → M (Spec.Coeff n))
    (high : 257 < p) (input : Input A c p x.mem)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ log z, Placed P x z A c p log ∧ run P log.length x = PMF.pure z ∧
      MoveOne (Moves.gridExponent A) (Moves.height A (Moves.gridExponent A))
        (Moves.repetitions (Moves.height A (Moves.gridExponent A)) (hot c n) 4) z.mem ∧
      ForestInput.moving A supply service c 4 =
        driver A supply service (z.mem 230).toNat (z.mem 231).toNat (z.mem 232).toNat := by
  obtain ⟨log,z,h⟩ := placed_run high input live here
  exact ⟨log,z,h,h.law,h.cert.result.moveOne,h.cert.result.moving supply service⟩

#print axioms text
#print axioms code
#print axioms clean
#print axioms text_size
#print axioms schedule
#print axioms driver
#print axioms Result.values
#print axioms moveOne_run
#print axioms runs
#print axioms release
#print axioms Placed.polynomial
#print axioms placed_moving
#print axioms Result.moving_law
#print axioms Boundary.rank_zero
#print axioms Boundary.no_rows
#print axioms Boundary.relocated

end CVPRelease.MoveCount
