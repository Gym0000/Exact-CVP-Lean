import ExactCVP.ReleaseWindowStep
import ExactCVP.ReleaseSpineBits
import ExactCVP.ReleaseWarmTargets
import ExactCVP.ReleaseNextNormFootprint
import ExactCVP.ReleaseNextNormLink

/-!
# A normalized physical projection step

At an arbitrary live PC, the first 154 instructions are exactly
`WindowStep.program`. The next instruction tests 55 and jumps directly
to the return PC at offset 191 on a full lower cut. Otherwise two copies
feed the actual 30-instruction `Scalar.normCore` at offset 157. Two more
copies return the canonical fraction to 56 and 57 before the transfer.
No gcd, bound, choice or next-frame data is supplied to the program.

* `release` starts from individual caller words and the resident cache.
  `Placed.actual` identifies the original selection and the placed branch.
  `Placed.budget` bounds the real price sum and every operand and write.
* `mem_writes` describes the 57 permitted destinations of the whole call.
  They are 20–28, 30–37, 40–66, 200–204, 206–209, 214–216 and 256.
  The appended positive path uses only 20, 21, 30, 33, 36, 37, 40, 56,
  57 and 256. In particular, 50–55 survive the entire appended text.
  On a terminal call `terminal_prefix` drops 56, 57 and 59–66 from the
  allowance. `Untouched` rules out reads as well as writes of 56 and 57.
* `handoff`, `indexed_width` and `reachable` use the mathematical bit
  hypotheses directly. `plan_interface` derives them from the original
  data and allows one common window for at most n+1 calls. The output list
  `payload` has six words at a stop and eight on a proper cut.
* `reload_placed` verifies the optional caller-side three-instruction
  update separately. Only that caller fragment writes 211–213.
  `linked_calls` exercises a single edge without a recursive driver.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open WindowStep (inputBits decoded)
open CacheRAM (Materialized)
open RationalChart (columnMap)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

/-- The geometric choice, cuts, gap and progress are those of the
unscaled problem. Cancellation preserves the exact successor selected
by the physical comparison, including ties. -/
theorem Placed.geometry (e : Placed a h C p (Pick.suffixData (gsLengthSq A) h) s P entry z L)
    (hn : 0 < n) (hs : 0 < s) :
    let xs := Pick.suffixData (gsLengthSq A) h
    let B := Pick.suffix (columnMap A) h
    let i := Pick.choose xs s n
    let r := Real.sqrt s
    let k := cut xs s n
    Pick.WindowSpec B r n i ∧
      z.mem 51 = (Pick.k B (Pick.r r n i) : ℤ) ∧
      z.mem 52 = (Pick.k B (Pick.upper r n i) : ℤ) ∧
      z.mem 53 = (Pick.rankGap B r n i : ℤ) ∧
      (z.mem 55 = 1 ↔ k = n-h) ∧
      ∀ ht : k < n-h, Pick.SuccessorSpec xs B r n i ⟨k,ht⟩ ((z.mem 56 : ℚ) / z.mem 57) := by
  intro xs B i r k
  obtain ⟨mid, br⟩ := e.actual
  have out := br.original.output
  obtain ⟨win, lo, hi, gap, _, proper⟩ := out.geometry hn hs
  have keep := (br.preserved le_rfl (w := z)
    (by rw [br.finish]; exact (PMF.mem_support_pure_iff ..).mpr rfl)).2.1
  refine ⟨win, (keep 51 (by decide) (by decide)).trans lo,
    (keep 52 (by decide) (by decide)).trans hi, (keep 53 (by decide) (by decide)).trans gap,
    e.output.words.2.1, fun ht => ?_⟩
  have val := (out.result.some ht).2.2.2.2
  rw [(e.output.result.some ht).2.2.2.2, ← val]
  exact proper ht

/-- Caller interface at the intrinsic code limit. The same code also has
`placed` at every larger limit and `exact_run` in any sufficient window.
The fraction may be unreduced and both words may be negative. -/
theorem release (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (hh : h ≤ n) (high : 257 ≤ a)
    (rank : entry.mem 205 = (n : ℤ)) (base : entry.mem 210 = (a : ℤ))
    (offset : entry.mem 211 = (h : ℤ)) (resident : Materialized a (cache D X y) entry.mem)
    (hs : 0 < s) (val : (entry.mem 212 : ℚ) / entry.mem 213 = s)
    (live : entry.halted = false) (here : At P entry.pc (program entry.pc)) :
    let p : Fraction := ⟨entry.mem 212, entry.mem 213⟩
    let C := cache D X y
    let xs := Pick.suffixData (gsLengthSq A) h
    let i := Pick.choose xs s n
    let k := (Pick.lowerCut xs s n i).val
    let j := fuel C h p xs s
    let L := entry.pc+191
    Runs (window a h C p) text entry.mem (ticks C h p) writes (Output a h C p xs s entry.mem) ∧
    PrefixIn text entry.mem j writes ∧
    ∃ z, Placed a h C p xs s P entry z L ∧
      run P j entry = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      SameOutside writes entry.mem z.mem ∧ Input a h C p z.mem ∧
      WordsAt z.mem 50 [↑i, ↑k, ↑(Pick.upperCut xs s n i).val, ↑(Pick.gap xs s n i),
        ↑(PickScan.power n i)] ∧
      (z.mem 55 = 1 ↔ k = n-h) ∧ decoded z.mem = Pick.afterCut xs s n i k ∧
      (k = n-h → j = WindowStep.fuel xs s n + 1 ∧
        PrefixIn text entry.mem j terminalWrites ∧
        z.mem 56 = entry.mem 56 ∧ z.mem 57 = entry.mem 57 ∧
        Untouched P entry j 56 ∧ Untouched P entry j 57) ∧
      (∀ ht : k < n-h,
        let q := Pick.nextVariance s (xs ⟨k, ht⟩) n i
        z.mem 55 = 0 ∧ z.mem 56 = q.num ∧ z.mem 57 = (q.den : ℤ) ∧
        0 < z.mem 56 ∧ 0 < z.mem 57 ∧ Nat.Coprime (z.mem 56).natAbs (z.mem 57).natAbs ∧
        (z.mem 56 : ℚ) / z.mem 57 = q) ∧
      z.time ≤ entry.time + fee a n L (inputBits C p) := by
  intro p C xs i k j L
  have x : Input a h C p entry.mem := ⟨rank, base, offset, rfl, rfl, resident⟩
  obtain ⟨z, out, go⟩ := placed rep full hn high hh hs val x live
  have e := go P here L le_rfl
  obtain ⟨path, pre, frame, det, pc, awake⟩ := e.returned
  obtain ⟨record, flag, decode⟩ := out.words
  refine ⟨path, pre, z, e, det, pc, awake, frame, out.input, record, flag, decode,
    fun stop => ?_, out.proper, (e.budget _ le_rfl).cost⟩
  obtain ⟨time, _, rest⟩ := e.stopped stop
  exact ⟨time, terminal_prefix rep full hn high hh hs val x stop, rest⟩

#print axioms WindowStep.program
#print axioms Scalar.normCore
#print axioms takeOps
#print axioms putOps
#print axioms reducePair
#print axioms guardPair
#print axioms text
#print axioms program
#print axioms host
#print axioms reload
#print axioms reloadProgram
#print axioms coreFuel
#print axioms armFuel
#print axioms tailFuel
#print axioms fuel
#print axioms ticks
#print axioms payload
#print axioms image
#print axioms core_size
#print axioms guard_size
#print axioms text_size
#print axioms program_length
#print axioms host_at
#print axioms text_clean
#print axioms text_checked
#print axioms scratch_sub
#print axioms scratch_card
#print axioms mem_writes
#print axioms writes_card
#print axioms terminal_card
#print axioms armFuel_eq
#print axioms core_trace
#print axioms take_trace
#print axioms put_trace
#print axioms guard_exact
#print axioms fraction_value
#print axioms output_of_reduced
#print axioms exact_run
#print axioms runs
#print axioms window_untouched
#print axioms Untouched.last_jump
#print axioms terminal_prefix
#print axioms guard_fetch
#print axioms branch
#print axioms metered
#print axioms operand_mono
#print axioms steps_bound
#print axioms placed
#print axioms Placed.caller
#print axioms Placed.geometry
#print axioms Placed.continue_run
#print axioms Output.projector
#print axioms Output.proper
#print axioms release
#print axioms payloadBits_eq
#print axioms pair_eq
#print axioms pair_fits
#print axioms input_bound
#print axioms read_bound
#print axioms Output.record_bits
#print axioms payload_growth
#print axioms handoff
#print axioms indexed_width
#print axioms reachable
#print axioms reload_placed
#print axioms plan_interface
#print axioms plan_fuel
#print axioms plan_with_reloads
#print axioms empty_suffix
#print axioms full_cut
#print axioms full_suffix
#print axioms nontrivial_gcd
#print axioms max_cases
#print axioms linked_at
#print axioms linked_calls

end CVPRelease.NextNorm
