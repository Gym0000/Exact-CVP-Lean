import ExactCVP.ReleaseNextNorm
import ExactCVP.ReleaseSpine
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseSpineRAMAccounting
import ExactCVP.ReleaseSpineRAMThree

/-!
# The physical descending projection spine

`program pc` has 230 instructions at every rank. The sole loop header is at
pc+2. On a positive rank it calls the original 191-instruction NextNorm
fragment at pc+11. Register 55 controls the choice between clearing the
loop flag and executing the three-instruction reload at pc+222.

* The five WindowStep ports are 205 (original rank), 210 (cache base),
  211 (initially zero), and 212–213 (signed fraction). Supply one additional
  address in 217. No record or scratch cell needs initialization.
* Records occupy six consecutive words in increasing time order. They are
  start offset, actual numerator, actual denominator, index, cut and stop bit.
  The first pair is stored verbatim. Each nonterminal successor is the
  canonical input pair of the following row. Register 217 returns the first
  unused address and 218 the number of rows.
* `release` uses the physical port words directly. `placed` quantifies the
  returned state before the host program and its code limit. `runs` gives a
  write reservation independent of the cuts. `Complete.instruction_count`
  gives the exact overhead. `Placed.prices` and `Placed.resources` describe
  every individual fetch and prefix on this same execution.
* `Timeline.calls` exposes the real placed intervals. `Visit.call` and
  `Visit.next` locate the nested calls and paid reloads. `Placed.stable`
  protects each committed row through all later steps. `Placed.terminal`
  excludes both reads and writes of 56 and 57 throughout the last iteration.
* `Output.readback` and `Output.link` prove the two traversal orders and the
  exact successor words. The observers specify memory contents only.
  `rank_zero`, `immediate_stop`, `threshold`, `zero_cut` and `three_visits`
  exercise the endpoints, a lower-cut tie and a maximal rank-two descent.
-/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open Spine (Frame plan)

variable {m n a d : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {entry : State} {P : Program}

open CacheRAM (Materialized cells)

/-- Live caller interface. The initial variance is determined by the two
physical words, whose signs and common factors are unrestricted subject
to strict positivity of their quotient. The destination reservation is
disjoint from the resident cache and may be immediately adjacent to it. -/
theorem release (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (high : 257 ≤ a) (dest : 257 ≤ d) (fresh : apart a (cells n) d (6*(n+1)))
    (rank : entry.mem 205 = (n : ℤ)) (base : entry.mem 210 = (a : ℤ))
    (offset : entry.mem 211 = 0) (resident : Materialized a (cache D X y) entry.mem)
    (positive : 0 < (entry.mem 212 : ℚ) / entry.mem 213)
    (pointer : entry.mem 217 = (d : ℤ)) (live : entry.halted = false)
    (here : At P entry.pc (program entry.pc)) :
    let p : Fraction := ⟨entry.mem 212, entry.mem 213⟩
    let initial := (entry.mem 212 : ℚ) / entry.mem 213
    let sq := gsLengthSq A
    let C := cache D X y
    let fs := plan sq initial n
    let k := fuel sq initial C p
    let E := writes d fs.length
    let L := entry.pc + 230
    let F := inputBits C p
    let addr := address a d n L
    Runs (workspace a d C p) text entry.mem (ticks n (width C p)) E
      (Output a d sq initial C p) ∧
    PrefixIn text entry.mem k E ∧
    ∃ z, Placed a d sq initial C p P entry z L ∧
      run P k entry = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      SameOutside E entry.mem z.mem ∧ Materialized a C z.mem ∧ z.mem 205 = (n : ℤ) ∧
      z.mem 217 = ((d+6*fs.length : ℕ) : ℤ) ∧ z.mem 218 = (fs.length : ℤ) ∧
      Stored z.mem d p fs ∧ readPlan n z.mem = fs ∧ readBackwards n z.mem = fs.reverse ∧
      Spine.Trace sq n fs ∧ 0 < fs.length ∧ fs.length ≤ n+1 ∧
      (fs.map Frame.cut).sum = n ∧ fs.Pairwise (fun f g => g.remaining < f.remaining) ∧
      (∀ g ∈ fs.tail, 0 < g.cut ∧ g.remaining < g.cols) ∧
      Timeline a d sq initial C p P entry L ∧ Terminal a d sq initial C p P entry z L ∧
      k ≤ steps n F ∧ z.time ≤ entry.time + polynomial n n.size F addr ∧
      Metered P entry z k addr (wordBound n F addr) E ∧
      ∀ j ≤ k, ∀ v ∈ (run P j entry).support, Prefix a d C p fs.length L entry z v := by
  intro p initial sq C fs k E L F addr
  have lay : Layout a d n := ⟨high, dest, fresh⟩
  have x : Input a 0 C p entry.mem := ⟨rank, base, offset, rfl, rfl, resident⟩
  obtain ⟨z, out, go⟩ := placed rep full lay positive rfl x pointer live
  have e := go P here L le_rfl
  have h := e.proof
  obtain ⟨forward, reverse⟩ := out.readback h.chain rfl
  have progress := e.progress
  rw [forward] at progress
  obtain ⟨lo, hi, cover, descent, tail, _⟩ := progress
  exact ⟨h.runs, h.path.writes, z, e, e.span.run, e.pc, e.awake, h.path.frame, out.cache,
    out.rank, out.cursor, out.count, out.rows, forward, reverse, h.chain, lo, hi, cover,
    descent, tail, e.timeline, e.terminal, e.count, by rw [← polynomial_eq]; exact e.time,
    e.prices, e.resources⟩

#print axioms NextNorm.program
#print axioms NextNorm.reloadProgram
#print axioms push
#print axioms sources
#print axioms emit
#print axioms save
#print axioms empty
#print axioms select
#print axioms advance
#print axioms body
#print axioms loop
#print axioms init
#print axioms text
#print axioms program
#print axioms host
#print axioms Spine.plan
#print axioms callFuel
#print axioms roundFuel
#print axioms spent
#print axioms fuel
#print axioms readInput
#print axioms readSuccessor
#print axioms readFrame
#print axioms readPlan
#print axioms readBackwards
#print axioms clean
#print axioms checked
#print axioms program_length
#print axioms sites
#print axioms complete
#print axioms runs
#print axioms Complete.instruction_count
#print axioms Complete.timeline
#print axioms Placed.terminal
#print axioms Placed.progress
#print axioms Placed.stable
#print axioms Output.link
#print axioms Output.readback
#print axioms polynomial
#print axioms polynomial_eq
#print axioms metered
#print axioms placed
#print axioms release
#print axioms rank_zero
#print axioms immediate_stop
#print axioms threshold
#print axioms zero_cut
#print axioms three_visits

end CVPRelease.SpineRAM
