import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseFlagLayout
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseRawCacheTests

/-!
# From the first flag multiplication to the size reduction arguments

`program` places one fixed 183-instruction image at the given PC. At entry the
current column, transform and free addresses are in 215, 216 and 217. The
rank, dimension and original denominator are in 240, 241 and 243.

* `runs` and `execute` give the library judgment and its exact path.
* `placed` gives the three live calls, all prefix frames and the charged run.
* `release` states the contract with the six input words and concrete results.
* `Output.backsolve` interprets the actual stored matrix and RHS under a
  common rational scale. `Output.flag_header` transports a caller's header.

The old free pointer is retained in 246 as the Gram base. The next available
word is in 232. The transform, any gaps and every older high word are preserved.
-/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column basis)

/-- The full cache image is linked at its real PC, including its internal jumps. -/
theorem program_image (pc : ℕ) :
    program pc = GramRAM.code (block setupOps) pc ++
      (CacheRAM.fullProgram (pc+12) ++ GramRAM.code (block finishOps) (pc+12+163)) := by
  change fragment ctl (.seq (lowered (block setupOps))
    (.seq (lowered CacheRAM.fullText) (lowered (block finishOps)))) pc = _
  simp only [LinftySVP.Algorithm.Structured.fragment_seq, setup_size, CacheRAM.full_size,
    CacheRAM.fullProgram, GramRAM.code]

variable {P : Program} {s v : State} {x u f m n w : ℕ} {D : ℤ} {X : Data m n} {y : Column m}

/-- All remaining fuel belongs to the continuation at the return PC. -/
theorem Execution.resume (h : Execution P s v x u f D X y w) (k : ℕ) :
    run P (ticks m n + k) s = run P k v := by
  rw [LinftySVP.Algorithm.run_add, h.deterministic, PMF.pure_bind]

/-- Complete handoff from six input words. The width is a proof parameter.
The frame covers all high memory below f, including both input arrays and
the gaps between them. There is no input requirement on the other header
words, the transform entries, the scratch registers or the incoming clocks. -/
theorem release
    (cols : s.mem 215 = (x : ℤ)) (change : s.mem 216 = (u : ℤ)) (free : s.mem 217 = (f : ℤ))
    (rank : s.mem 240 = (n : ℤ)) (rows : s.mem 241 = (m : ℤ)) (den : s.mem 243 = D)
    (pos : 0 < D) (high : 258 ≤ x) (columns : x + (n+1)*m ≤ u) (transform : u + n*n ≤ f)
    (packed : GramRAM.Packed s.mem x X y) (ind : LinearIndependent ℚ (basis X).col)
    (small : GramRAM.Small w X y) (width : bits D ≤ w) (clean : Guest.Clean f s.mem)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let a := f + (n+1)*m
    let d := a + CacheRAM.cells n
    let E := writes f m n
    Runs (window f m n w) text s.mem (ticks m n) E (Output x u f D X y w s.mem) ∧
    PrefixIn text s.mem (ticks m n) E ∧ ticks m n ≤ tickBound m n ∧
    ∃ v, Execution P s v x u f D X y w ∧
      run P (ticks m n) s = PMF.pure v ∧ v.pc = s.pc + 183 ∧ v.halted = false ∧
      SameOutside E s.mem v.mem ∧
      PrefixBounds P s (ticks m n) d (wordBound m n w f.size s.pc.size) ∧
      v.time ≤ s.time + clockBound m n w f.size s.pc.size ∧
      v.mem 244 = (x : ℤ) ∧ v.mem 245 = (u : ℤ) ∧ v.mem 246 = (f : ℤ) ∧
      v.mem 230 = (n : ℤ) ∧ v.mem 231 = (a : ℤ) ∧ v.mem 232 = (d : ℤ) ∧
      v.mem 240 = (n : ℤ) ∧ v.mem 241 = (m : ℤ) ∧ v.mem 243 = D ∧
      (∀ j, 240 ≤ j → j ≤ 255 → j ≠ 244 → j ≠ 245 → j ≠ 246 → v.mem j = s.mem j) ∧
      (∀ j, 257 ≤ j → j < f → v.mem j = s.mem j) ∧
      GramRAM.Packed v.mem x X y ∧
      GramRAM.Packed v.mem f (GramCore.run X y n).cols (GramCore.run X y n).target ∧
      CacheRAM.Materialized a (GramRebase.cache D X y) v.mem ∧
      WordsAt v.mem a (CacheRAM.words (GramRebase.cache D X y)) ∧
      CacheRAM.Stores P s (ticks m n) a n v.mem ∧
      Backsolve.Target (coefficients v.mem n) (rhs v.mem n) (basis X) (GramCore.cast y) ∧
      Guest.Clean d v.mem ∧ ∀ k, run P (ticks m n + k) s = run P k v := by
  have input : Input x u f D X y s.mem :=
    ⟨⟨cols, change, free, rank, rows, den⟩, ⟨high, columns, transform⟩, packed, clean⟩
  obtain ⟨v, done⟩ := placed input ind small pos width live here
  have out := done.result
  have held (j : ℕ) (lo : 240 ≤ j) (hi : j ≤ 243) : v.mem j = s.mem j :=
    out.header j lo (by omega) (by omega) (by omega) (by omega)
  exact ⟨done.toCharged.runs, done.toCharged.prefixIn, ticks_le m n, v, done,
    done.deterministic, done.next, done.live, done.frame, done.operands, done.clock,
    out.cols, out.change, out.free, out.rank, out.cache, out.dest,
    (held 240 le_rfl (by decide)).trans rank, (held 241 (by decide) (by decide)).trans rows,
    (held 243 (by decide) le_rfl).trans den, out.header, out.high, out.source, out.gram,
    out.materialized, out.materialized.flat, done.stores, out.integerTarget ind, out.clean,
    done.resume⟩

#print axioms setupOps
#print axioms finishOps
#print axioms CacheRAM.fullProgram
#print axioms text
#print axioms program
#print axioms base
#print axioms dest
#print axioms ticks
#print axioms tickBound
#print axioms clockBound
#print axioms program_image
#print axioms program_length
#print axioms coin_free
#print axioms execute
#print axioms runs
#print axioms placed
#print axioms Execution.resume
#print axioms release
#print axioms Output.backsolve
#print axioms Output.reduction
#print axioms Output.flag_header
#print axioms empty
#print axioms zero_rank
#print axioms relocated

end CVPRelease.RawCache
