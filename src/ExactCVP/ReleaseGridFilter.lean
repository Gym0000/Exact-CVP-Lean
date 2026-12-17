import ExactCVP.ReleaseWindowStep
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseGridFilterGrid
import ExactCVP.ReleaseGridFilterTests
import ExactCVP.ReleaseGridFilterMixed
import ExactCVP.ReleaseGridFilterSpace

/-!
# Physical filtering of an ordered width table

The 158-instruction fragment takes rank in 205, cache base in 210,
grid base and pair count in 110 and 111, depth in 120 and first free
word in 212. At PC + 19 it calls the 125-instruction WindowStep search
with offset zero. The returned lower cut in 51 controls the branch at
PC + 145. Equality keeps the pair. No reduction or reordering occurs.

* `release` accepts any positive list, with duplicates. Read the base,
  pair count and new frontier from 119, 115 and 212.
* `grid` reads precisely the list used in GridSolve. `from_grid` also
  accepts the generator's own return registers via six paid instructions.
* `placed` quantifies over arbitrary continuations. `Timeline.index`
  exposes both actual states of each embedded search, its charge,
  the signed test and the indirect transfers. `Placed.preserved` protects
  the source, the old high words, 105 and 220 through 255 at every tick.
* `cold_hot` reads the second depth from 121. The 320-instruction wrapper
  saves the cold descriptor in 122 and 123 and leaves the hot descriptor
  in 119 and 115. The output tables are adjacent. `dual_placed` allows
  arbitrary depths and arbitrary positive tables.
* `fee` bounds the real host charge by a polynomial per input pair,
  plus fixed overhead. It uses the maximum raw field length and
  the bit lengths of the pointers, depth and code limit. `Placed.peak_at`
  also bounds peak space at every prefix of the call.
* `empty_run`, `duplicate_run` and `mixed_run` cover zero rows, equal
  widths with different encodings, and a failed row between two exact
  threshold hits.
-/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP.Parameters (Schedule cold hot)

/-- Caller contract for an ordered, possibly unreduced list of positive
pairs. The same exact tick count witnesses the returned data, writes,
chronological search visits, instruction prices and continuation. -/
theorem release (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (ha : 257 ≤ a) (hp : 257 ≤ p) (ca : a+CacheRAM.cells n ≤ b)
    (gp : p+2*qs.length ≤ b) (positive : Positive qs)
    (rank : s.mem 205 = (n : ℤ)) (base : s.mem 210 = (a : ℤ))
    (resident : Materialized a (cache D X y) s.mem)
    (ptr : s.mem 110 = (p : ℤ)) (size : s.mem 111 = (qs.length : ℤ))
    (table : WordsAt s.mem p (pack qs)) (depth : s.mem 120 = (d : ℤ))
    (free : s.mem 212 = (b : ℤ)) (live : s.halted = false)
    (here : At P s.pc (program s.pc)) :
    let C := cache D X y
    let ys := accepted A d qs
    let E := writes b ys.length
    let L := s.pc+158
    let f := fuel A d qs
    Runs (window a b d C qs) text s.mem (ticks n qs.length) E (Result a C A p b d qs) ∧
    f ≤ ticks n qs.length ∧ PrefixIn text s.mem f E ∧
    ∃ z, Placed a C A p b d qs P s z L ∧ run P f s = PMF.pure z ∧
      z.pc = L ∧ z.halted = false ∧ WritePrefix P s f E ∧ SameOutside E s.mem z.mem ∧
      Timeline a C A p b d qs P s ∧ Materialized a C z.mem ∧ WordsAt z.mem p (pack qs) ∧
      z.mem 119 = (b : ℤ) ∧ z.mem 115 = (ys.length : ℤ) ∧
      z.mem 212 = ((b+2*ys.length : ℕ) : ℤ) ∧ WordsAt z.mem b (pack ys) ∧
      readback z.mem = (qs.map GridSolve.decode).filter (GridSolve.allowed A d) ∧
      z.time ≤ s.time + fee a b d n L (fields C qs) qs.length ∧
      ∀ j, run P (f+j) s = run P j z := by
  intro C ys E L f
  have args : Input a C p b d qs s.mem :=
    ⟨⟨rank,base,resident,table⟩, ⟨ptr,size,depth⟩, free⟩
  obtain ⟨z, go⟩ := placed rep full hn ⟨ha,hp,ca,gp⟩ positive args live
  have e := go P here L le_rfl
  obtain ⟨path, pc, awake⟩ := e.returned
  exact ⟨e.runs, fuel_le .., e.execution.pre, z, e, path, pc, awake, e.execution.stores,
    e.execution.frame, e.timeline, e.result.src.resident, e.result.src.table,
    e.result.start, e.result.count, e.result.frontier, e.result.table, e.result.decode,
    e.time, e.execution.resume⟩

/-- The grid count is the number of pairs, including the seed square.
The physical count and base determine the exact logical positions. -/
theorem grid (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n (GridRAM.count m n (Grid.entryBits A)))
    (rank : s.mem 205 = (n : ℤ)) (base : s.mem 210 = (a : ℤ))
    (resident : Materialized a (cache D X y) s.mem)
    (ptr : s.mem 110 = (p : ℤ)) (size : s.mem 111 = (GridRAM.count m n (Grid.entryBits A) : ℤ))
    (table : WordsAt s.mem p (pack (Grid.squares (Grid.matrixGrid A))))
    (depth : s.mem 120 = (d : ℤ)) (free : s.mem 212 = (b : ℤ))
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let qs := GridRAM.output A
    let C := cache D X y
    let L := s.pc+158
    ∃ z, Placed a C A p b d qs P s z L ∧ run P (fuel A d qs) s = PMF.pure z ∧
      z.pc = L ∧ z.halted = false ∧
      (List.range (z.mem 115).toNat).map (pairValue z.mem b) = GridSolve.positions A d ∧
      z.mem 115 = ((GridSolve.positions A d).length : ℤ) ∧
      z.mem 212 = ((b+2*(GridSolve.positions A d).length : ℕ) : ℤ) ∧
      WordsAt z.mem b (pack (accepted A d qs)) ∧
      z.time ≤ s.time + fee a b d n L (fields C qs) qs.length := by
  intro qs C L
  rw [← GridRAM.output_length A] at l size
  have args : Input a C p b d qs s.mem :=
    ⟨⟨rank,base,resident,table⟩, ⟨ptr,size,depth⟩, free⟩
  obtain ⟨z, go⟩ := placed rep full hn l (grid_positive A) args live
  have h := go P here L le_rfl
  obtain ⟨path,pc,awake⟩ := h.returned
  have read := h.result.positions
  have length := h.result.length
  rw [read] at length
  rw [readback, h.result.start, Int.toNat_natCast] at read
  rw [length]
  exact ⟨z,h,path,pc,awake,read,h.result.count,h.result.frontier,h.result.table,h.time⟩

/-- The two position lists used by GridSolve.walk coexist on return.
No validity or growth condition on the schedule is required. -/
theorem cold_hot (c : Schedule) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (l : Layout a p b n (GridRAM.output A).length)
    (input : Input a (cache D X y) p b (cold c n) (GridRAM.output A) s.mem)
    (second : s.mem 121 = (hot c n : ℤ)) (live : s.halted = false)
    (here : At P s.pc (dualProgram s.pc)) :
    let qs := GridRAM.output A
    let C := cache D X y
    let d := cold c n
    let e := hot c n
    let L := s.pc+320
    let f := dualSteps A d e qs
    Runs (dualWindow a b d e C qs) dual s.mem (dualTicks n qs.length)
      (dualWrites b (accepted A d qs).length (accepted A e qs).length)
      (DualResult a C A p b d e qs) ∧
    ∃ z, DualPlaced a C A p b d e qs P s z L ∧ run P f s = PMF.pure z ∧ z.pc = L ∧
      z.halted = false ∧ coldRead z.mem = GridSolve.positions A d ∧
      readback z.mem = GridSolve.positions A e ∧
      z.mem 212 = ((dest A (dest A b d qs) e qs : ℕ) : ℤ) ∧
      z.time ≤ s.time + dualFee a b d e n L (fields C qs) qs.length := by
  intro qs C d e L f
  have pos := grid_positive A
  obtain ⟨z, go⟩ := dual_placed rep full hn l pos input second live
  have h := go P here L le_rfl
  exact ⟨dual_runs rep full hn l pos input second, z,h,h.execution.span.run,h.execution.pc,
    h.execution.live,h.result.cold.decode,h.result.hot.positions,h.result.hot.frontier,h.time⟩

#print axioms initOps
#print axioms fetchOps
#print axioms emitOps
#print axioms select
#print axioms visit
#print axioms scan
#print axioms finishOps
#print axioms switchOps
#print axioms handoffOps
#print axioms text
#print axioms program
#print axioms WindowStep.searchProgram
#print axioms fromGrid
#print axioms gridProgram
#print axioms dual
#print axioms dualProgram
#print axioms ordered
#print axioms scan_exact
#print axioms runs
#print axioms clock_strict
#print axioms visit_at
#print axioms Placed.preserved
#print axioms placed
#print axioms release
#print axioms grid
#print axioms from_grid
#print axioms dual_placed
#print axioms cold_hot
#print axioms empty_run
#print axioms all_rejected
#print axioms duplicate_run
#print axioms mixed_run
#print axioms Placed.peak_at

end CVPRelease.GridFilter
