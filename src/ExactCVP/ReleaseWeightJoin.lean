import ExactCVP.ReleaseWeighted
import ExactCVP.ReleaseWeightJoinDirty

/-!
# Charged construction of the shared weighted cumulative table

The single fixed fragment `text` returns after 261 code locations. It installs
the scoring registers, calls `ScoreRAM.tableText`, squares the common scale,
packs the unreduced pairs, and calls `WeighAll.fullText` once. All four writable
arrays can contain arbitrary data at entry.

The immutable header has m, h, p, N, D and b in 230 through 235, with the two
fields of Q in 217 and 218. Starting at p are the cleared projected matrix in
row-major order, its target, and the N child rows of stride h. Immediately after
them come N numerators, 2N interleaved fields, N weights and N inclusive sums.
On return 220 through 224 hold the pair base, count, weight base, cumulative
base and child base. Register 25 holds the true total.

* `runs` and `series_runs` compose in a caller's window. `of_input` uses the
  actual data widths for arbitrary positive precision.
* `placed` and `series_placed` use caller-supplied width bounds. `wire_placed`
  derives them from the original input length and a coefficient bound.
* `release` gives the series result, all prefix guarantees and prices in one
  execution. `SeriesResult.cell` and `Result.child` use the returned pointers.
  Random selection is left to the consumer of this table.

Dependency order after ReleaseWeighted is Text, Layout, PackStep, PackLoop,
Pack, Setup, Score, Runs, Series, Cost, Placed, Wire, Boundary, Example, Dirty,
then this entry.
-/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open GramScale (common numerator)

variable {p m l k b n d r : ℕ} {Q : ℚ} {t : Fin m → ℚ}

/-- Composition directly from the physical input. The maximum word lengths
used to price this call are logical bounds and occupy no machine registers. -/
theorem of_input {B : Basis m l} {xs : List (Coeff (l-k))} {u : Memory}
    (full : LinearIndependent ℚ B.col) (hk : k ≤ l)
    (pos : 0 < xs.length) (hq : 0 < Q) (hb : 0 < b) (high : 258 ≤ p)
    (entry : Input p B t k xs Q b u) :
    let o := scoreBase p m (l-k) xs.length
    let W := window o xs.length (inputBits B t k xs) m (l-k) (bits (common B t k))
      (ScalarBounds.ratBits Q) b
    Runs W text u (ticks m (l-k) xs.length b) (writes o xs.length)
      (Result p B t k xs pos Q b) := by
  intro o W
  exact runs (W := W) full hk pos hq hb high le_rfl (input_bounds ..) le_rfl entry

variable {B : Basis m (15*d+r)} {xs : List (Coeff (15*d+r-k))} {P : Program} {s : State}

/-- The common scale, variance, precision, shape and raw arrays are the only
physical inputs. This statement requires no upper bound on memory outside them.
The same run witnesses every output, all intermediate frames and the price sum. -/
theorem release (full : LinearIndependent ℚ B.col) (hk : k ≤ 15*d+r)
    (pos : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (entry : Input p B t k xs Q (precision xs.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let h := 15*d+r-k
    let N := xs.length
    let b := precision N n
    let o := scoreBase p m h N
    let E := writes o N
    let D := common B t k
    let T := ReverseRAM.seriesTable B t xs pos Q n
    let w := inputBits B t k xs
    let e := bits D
    let f := ScalarBounds.ratBits Q
    let W := window o N w m h e f b
    ∃ (z : State) (j : ℕ), j ≤ N * (m*(10*h+17) + 201*b + 596) + 53 ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+261 ∧ z.halted = false ∧
      Steps W text s.mem z.mem j ∧ PrefixIn text s.mem j E ∧ SameOutside E s.mem z.mem ∧
      WritePrefix P s j E ∧
      (∀ i ≤ j, ∀ u ∈ (run P i s).support, SameOutside E s.mem u.mem ∧
        Input p B t k xs Q b u.mem) ∧
      SeriesResult p B t k xs pos Q n z.mem ∧
      DataBits o N m h w e b z.mem ∧
      z.mem 220 = (pairs o N : ℤ) ∧ z.mem 221 = (N : ℤ) ∧
      z.mem 222 = (weights o N : ℤ) ∧ z.mem 223 = (sums o N : ℤ) ∧
      z.mem 224 = (rowBase p m h : ℤ) ∧
      (∀ i : Fin N, z.mem (o+i.val) = numerator B t k (xs.get i) ∧
        z.mem (pairs o N+2*i.val) = numerator B t k (xs.get i) ∧
        z.mem (pairs o N+2*i.val+1) = D*D ∧
        z.mem (weights o N+i.val) = (Suffix.lookup T i : ℤ) ∧
        z.mem (sums o N+i.val) = (Weights.cumulative (Suffix.lookup T) i : ℤ) ∧
        ∀ a : Fin h, z.mem (rowBase p m h+i.val*h+a.val) = xs.get i a) ∧
      (∃ start, Prefix.PrefixResult start (weights o N) (sums o N)
        (List.ofFn (Suffix.lookup T)) z.mem) ∧
      z.mem 25 = (Suffix.total T : ℤ) ∧ z.mem (sums o N+(N-1)) = z.mem 25 ∧
      2^b ≤ Suffix.total T ∧ Suffix.total T ≤ N*2^b ∧
      (∀ ticket < Suffix.total T, ∃! i, Prefix.TicketCell z.mem (sums o N) N ticket i) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s j (limit o N)
        (wordBound p m h N w e f b s.pc) ∧
      (∃ q op, GaussRAM.PriceTrace P s z j q op ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (q i).mem (op i)) ∧
      z.peak ≤ max s.peak (space s.mem + 2*(z.time-s.time)) ∧
      z.time ≤ s.time + unitCost p m h N w e f b s.pc * j ∧
      z.time ≤ s.time + polynomial p m h N w e f b s.pc := by
  intro h N b o E D T w e f W
  obtain ⟨z, j, x⟩ := series_placed full hk pos hq high (input_bounds ..) entry live code
  have out := x.call.result
  have table := out.shared
  obtain ⟨pair, len, wt, cum, ptr, _⟩ := out.physical.pointers
  refine ⟨z, j, x.count, x.returned, x.pc, x.call.live, x.call.steps, x.call.written,
    x.call.frame, x.targets, fun _ hi _ hu => x.during hi hu, out,
    out.physical.data_bits full hk hq (input_bounds ..), pair, len, wt, cum, ptr, ?_,
    table.certificate, table.mass, table.last, table.range.1, table.range.2,
    fun _ ht => table.tickets ht, x.words, x.trace, x.peak, x.elapsed, x.time_poly⟩
  intro i
  obtain ⟨raw, num, den⟩ := out.physical.fields full hk i
  exact ⟨raw, num, den, table.weight i, table.cell i, out.physical.entry.children i⟩

-- Fixed programs and their imported components.
#print axioms ScoreRAM.tableText
#print axioms WeighAll.fullText
#print axioms setup
#print axioms prepare
#print axioms install
#print axioms locate
#print axioms transferPair
#print axioms packLoop
#print axioms packText
#print axioms text
#print axioms program

-- Machine, numerical, resource and boundary certificates.
#print axioms clean
#print axioms text_size
#print axioms mem_writes
#print axioms writes_card
#print axioms ticks_eq
#print axioms width_eq
#print axioms budget_le
#print axioms score_run
#print axioms pack_run
#print axioms runs
#print axioms of_input
#print axioms series_runs
#print axioms placed
#print axioms series_placed
#print axioms wire_placed
#print axioms Result.data_bits
#print axioms Result.child
#print axioms SeriesResult.cell
#print axioms SeriesResult.minimum
#print axioms Shared.data_bits
#print axioms Shared.tickets
#print axioms release
#print axioms Boundary.zero_stride
#print axioms Boundary.singleton
#print axioms Boundary.dirty_execution
end CVPRelease.WeightJoin
