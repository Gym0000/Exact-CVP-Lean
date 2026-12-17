import ExactCVP.ReleaseCleanJoint
import ExactCVP.ReleaseCorrBatch
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseCleanSetupDirect
import ExactCVP.ReleaseCleanSetupSparse

/-!
# Paid setup for stable selection and checked trimming

The main entry is `program pc`. The fixed text consists of a 25-instruction
cutoff guard, a 36-instruction descriptor builder and the original
320-instruction CleanJoint fragment. The program falls through to pc + 381.

| Entry registers | Meaning |
| --- | --- |
| 120, 121 | m, n |
| 122, 123 | signed matrix and target bases |
| 102, 107 | survivor base and length, as returned by CorrBatch |
| 130, 131 | natural cutoff parameters a, d |
| 132, 133, 134 | positive common scale e, signed numerator b, positive denominator q |
| 135 | first free address F |

The three resident inputs lie in [258, F) and need no particular order.
The scratch interval begins at F. It contains keys, scores, three sparse
dictionaries, winner IDs, winner rows, compact scores, trim IDs and
checked rows, in that order. The setup uses the binary length of u for
the guard and n doublings for the dictionary capacity. It never reads
scratch data. The score scale and margin need no normalization.

| Return registers | Meaning |
| --- | --- |
| 41, 218 | checked count and row-major output base |
| 248 | exclusive end F + 5*u + 3*2^n + 2*u*n |
| 215, 220 | representative count and minimum score, zero on empty |
| 22, 46 | internal power and signed excess over that power |

The guard can overwrite registers 130 and 131. It limits the internal
exponent to min (a + 18*d) u.size. Both answers and the sign test for
overflow are proved against the original public parameters. To expose
the full power as a word, use `exactProgram pc` and `exact_release`.
That entry falls through to pc + 356 and its cost includes that word's
full width.

* `release` gives a single physical return, RAM contract and all prefixes.
* `from_memory` takes the three arrays directly from the entry memory.
* `consumer` identifies both list specifications for actual survivors.
* `after_batch` concatenates a CorrBatch execution with this call.
* `Placed.reuse` gives the layout and resident data for a subsequent call.
* `Placed.sparse` protects all unobserved dictionary cells at every tick.
* `Placed.equal_cap` and `Placed.overflow` distinguish equality and rejection.
-/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

/-- All observations use one clocked execution. No upper bound on a
field, a pointer, the placement or any old scratch value is an argument. -/
theorem release (h : High D xs.length m n) (input : Input D X V xs s.mem)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let u := xs.length
    let ys := answer D A t xs
    let w := dataWidth D u m n s.mem
    let L := s.pc+381
    let E := writes D A t X V xs
    ∃ z k, Placed L D A t X V xs P s z k ∧
      Runs (window D u m n w) text s.mem (ticks D u m n) E
        (fun v => v = z.mem ∧ Output D u ys v) ∧
      execute P k s = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      z.mem 41 = (ys.length : ℤ) ∧ z.mem 218 = (dst D u n : ℤ) ∧
      TrimRAM.readRows n z.mem = ys ∧ Edge.TableAt z.mem (dst D u n) ys.get ∧
      WordsAt z.mem (dst D u n)
        (List.ofFn (fun j : Fin (ys.length*n) => ys.get j.divNat j.modNat)) ∧
      z.mem 248 = ((D.free + 5*u + 3*2^n + 2*(u*n) : ℕ) : ℤ) ∧
      High (following D z.mem) ys.length m n ∧
      (0 < z.mem 46 ↔ 2^(D.a+18*D.d) < (rawRows D A t xs).length) ∧
      k ≤ (u+1)*rate u m n ∧ z.time ≤ s.time + timeBound D u m n w L ∧
      z.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem) + 2*(z.time-s.time) ∧
      LinkedBounds.PrefixBounds P s k (nextFree D u n) (wordBound D u m n w L) ∧
      E.card ≤ 158 + u*(8+2*n) ∧ PrefixIn text s.mem k E ∧ WritePrefix P s k E ∧
      SameOutside E s.mem z.mem ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support,
        b.halted = false ∧ s.time ≤ b.time ∧ b.time ≤ s.time + timeBound D u m n w L ∧
        SameOutside E s.mem b.mem ∧
        Edge.TableAt b.mem D.matrix X ∧ Edge.RowAt b.mem D.target V ∧
        Edge.TableAt b.mem D.source xs.get ∧
        (∀ i, 256 < i → (i < D.free ∨ nextFree D u n ≤ i) → b.mem i = s.mem i) ∧
        ∀ i, ys.length*n ≤ i → i < u*n → b.mem (dst D u n+i) = s.mem (dst D u n+i) := by
  obtain ⟨z, k, p⟩ := placed h input scale qpos live code le_rfl
  have path := p.phase.path
  refine ⟨z, k, p, p.runs, path.path, path.pc, path.live, p.out.count, p.out.address,
    p.out.rows, p.out.dense, p.out.words, p.out.next.trans (congrArg Nat.cast (nextFree_eq ..)),
    p.reuse.2.1, p.measure.2.2, path.bound.trans (ticks_le ..), p.charge,
    (p.peak live code).2, p.words, space_bound scale qpos xs,
    path.prefixIn, path.writes, path.frame, ?_⟩
  intro j hj b hb
  obtain ⟨running, start, cost, frame⟩ := p.during hj hb
  obtain ⟨matrix, target, source⟩ := p.resident hj hb
  exact ⟨running, start, cost, frame, matrix, target, source, p.outside hj hb, p.tail hj hb⟩

-- Executable instructions and images.
#print axioms Setup.powText
#print axioms Setup.sizeText
#print axioms CleanJoint.program
#print axioms sizeOps
#print axioms testOps
#print axioms limitOps
#print axioms limitLoop
#print axioms limitText
#print axioms loadOps
#print axioms scalarOps
#print axioms indexOps
#print axioms tailOps
#print axioms setup
#print axioms exactText
#print axioms exactProgram
#print axioms text
#print axioms program

-- Placement, composition, cost and frames.
#print axioms clean
#print axioms program_length
#print axioms High.layout
#print axioms nextFree_eq
#print axioms setup_run
#print axioms exact_run
#print axioms exact_release
#print axioms limit_run
#print axioms run
#print axioms placed
#print axioms from_memory
#print axioms exact_consumer
#print axioms consumer
#print axioms after_batch
#print axioms word_bits
#print axioms price_le
#print axioms space_bound
#print axioms Placed.sparse
#print axioms Placed.reuse
#print axioms Placed.peak
#print axioms release

-- Cutoff and physical boundary checks.
#print axioms empty_placed
#print axioms Placed.equal_cap
#print axioms Placed.overflow
#print axioms Placed.negative
#print axioms Test.equal_cap
#print axioms Test.threshold
#print axioms Test.overflow
#print axioms Test.empty
#print axioms Test.zero_stride
#print axioms Test.sparse128

end CVPRelease.CleanSetup
