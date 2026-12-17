import ExactCVP.ReleaseWeightJoin
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseEndLeaf
import ExactCVP.ReleaseScaledWeightsGreedy
import ExactCVP.ReleaseScaledWeightsBoundary
import ExactCVP.ReleaseScaledWeightsPacked

/-!
# Constructing a shared series table on a changed basis

`release` uses the current represented basis with its resident positive
multiplier D. The caller supplies the projected integer arrays and their
scale at the cut. The fixed WeightJoin program computes the signed scores,
packs their unreduced pairs and builds the full weight and prefix arrays.

* `Common.score` works on any commonly scaled matrix and target.
  `at_cut` and `cut_score` apply this to GramRebase without clearing again.
* `runs` handles arbitrary positive precision. `series_runs`, `cut_runs`
  and `of_input` give composable calls at the precision used by the reader.
* `placed` accepts external bit bounds for X, y, D, the children and Q.
  `release` derives them from these inputs. The word and time bounds use
  the bit lengths of the child count, array base and entry PC.
* `reader_runs` and `reader_placed` specialize to EndLeaf using its derived
  variance. `Handoff.sample` gives the two shared arrays for every tape.
* `greedy_placed` specializes to any stage and history of Greedy.replay.
* `build_placed` appends nine register operations to install the reader
  descriptors. `read_placed` and `read_runs` continue through EndLeaf on
  the supplied tagged tape. These optional compositions need its other
  inputs in `Side`, matching pointers and a separated layout. See
  `packed_layout` and `packed_input` for witnesses and `kept_source` for the
  additional frame of an appended leaf.
* `Boundary.dirty_execution` checks a column subtraction that changes
  the denominator product, with repeated minima and exact cutoff ties.

Build the ReleaseScaledWeights files in suffix order Scores, Runs, Series,
Placed, Cost, Reader, Greedy, Example, Dirty, Boundary, Bridge, Build, Read,
Layout, Packed, then this entry.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (bits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (Entry rowBase scoreBase pairs weights sums limit writes ticks text program
  precision window Execution DataBits)
open Suffix (total lookup)

variable {m d r k p n : ℕ} {X : Data m (15*d+r)} {y : Column m} {D : ℤ}
    {A : Basis m (15*d+r)} {t : Fin m → ℚ} {xs : List (Coeff (15*d+r-k))}
    {Q : ℚ} {P : Program} {s : State}

/-- All physical conclusions concern the same run in the supplied host.
No bound on old memory, initial clock or incoming peak is needed. -/
theorem release (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ 15*d+r)
    (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (entry : Entry p (projected X y k) (GramCore.run X y k).target xs.get
      (scale X y D k) Q (precision xs.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let h := 15*d+r-k
    let N := xs.length
    let b := precision N n
    let o := scoreBase p m h N
    let E := writes o N
    let S := scale X y D k
    let M := projected X y k
    let v := (GramCore.run X y k).target
    let T := ReverseRAM.seriesTable A t xs ne Q n
    let g := GramActual.field m (15*d+r) (basisBits X y)
    let w := g + WeightJoin.tableBits xs.get
    let e := g + bits D
    let f := ScalarBounds.ratBits Q
    let W := window o N w m h e f b
    let B := wordPoly p.size m h N.size w e f b s.pc.size
    let cost := (N+1)*feePoly p.size m h N.size w e f b s.pc.size
    ∃ (z : State) (j : ℕ),
      Execution P s z j p m h N w e f b (Output p X y D A t k xs ne Q n)
        (Input p X y D k xs Q b) ∧
      Runs W text s.mem (ticks m h N b) E (Output p X y D A t k xs ne Q n) ∧
      j ≤ N * (m*(10*h+17) + 201*b + 596) + 53 ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+261 ∧ z.halted = false ∧
      Steps W text s.mem z.mem j ∧ PrefixIn text s.mem j E ∧ SameOutside E s.mem z.mem ∧
      WritePrefix P s j E ∧ E.card = 36 + 5*N ∧
      (∀ i ≤ j, ∀ u ∈ (run P i s).support, SameOutside E s.mem u.mem ∧
        Entry p M v xs.get S Q b u.mem) ∧
      (∀ i < j, ∀ u ∈ (run P i s).support, s.pc ≤ u.pc ∧ u.pc < z.pc) ∧
      Output p X y D A t k xs ne Q n z.mem ∧ DataBits o N m h w e b z.mem ∧
      z.mem 220 = (pairs o N : ℤ) ∧ z.mem 221 = (N : ℤ) ∧
      z.mem 222 = (weights o N : ℤ) ∧ z.mem 223 = (sums o N : ℤ) ∧
      z.mem 224 = (rowBase p m h : ℤ) ∧ 0 < S ∧
      (∀ i : Fin N, z.mem (o+i.val) = numerator M v (xs.get i) ∧
        z.mem (pairs o N+2*i.val) = numerator M v (xs.get i) ∧
        z.mem (pairs o N+2*i.val+1) = S*S ∧
        (z.mem (pairs o N+2*i.val) : ℚ) / (z.mem (pairs o N+2*i.val+1) : ℚ) =
          RationalReader.score A t xs.get i ∧
        z.mem (weights o N+i.val) = (lookup T i : ℤ) ∧
        z.mem (sums o N+i.val) = (Weights.cumulative (lookup T) i : ℤ) ∧
        ∀ a : Fin h, z.mem (rowBase p m h+i.val*h+a.val) = xs.get i a) ∧
      PickRow.Cumulative T (sums o N) z.mem ∧
      (∃ start, Prefix.PrefixResult start (weights o N) (sums o N)
        (List.ofFn (lookup T)) z.mem) ∧
      z.mem 25 = (total T : ℤ) ∧ z.mem (sums o N+(N-1)) = z.mem 25 ∧
      2^b ≤ total T ∧ total T ≤ N*2^b ∧
      (∀ ticket < total T, ∃! i, Prefix.TicketCell z.mem (sums o N) N ticket i) ∧
      PrefixBounds P s j (limit o N) B ∧
      (∃ path op, GaussRAM.PriceTrace P s z j path op ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (path i).mem (op i)) ∧
      z.time ≤ s.time + cost ∧ z.peak ≤ max s.peak (space s.mem + 2*cost) ∧
      ∀ more, run P (j+more) s = run P more z := by
  intro h N b o E S M v T g w e f W B cost
  have small := basis_small X y
  have rows := WeightJoin.table_bound xs.get le_rfl
  obtain ⟨z, j, x⟩ := placed rep full hk ne hq high small le_rfl rows le_rfl entry live code
  have out := x.call.result
  have pay := charged x live
  have table := out.shared
  obtain ⟨words, time, peak⟩ := polynomial x
  obtain ⟨pair, len, wt, cum, ptr, _⟩ := out.physical.pointers
  have lo : 258 ≤ o := by unfold o scoreBase rowBase WeightJoin.targetBase; omega
  refine ⟨z, j, x, x.call.runs, x.count, x.returned, x.pc, x.call.live, x.call.steps,
    x.call.written, x.call.frame, x.targets, WeightJoin.writes_card o N lo,
    fun _ hi _ hu => x.during hi hu, fun _ hi _ hu => EndLeaf.first_return pay hi hu, out,
    out.physical.data_bits hq (cut_bounds rep full small le_rfl rows le_rfl), pair, len, wt,
    cum, ptr, out.physical.positive, ?_, (PickRow.cumulative_iff T).mpr table.cell,
    table.certificate, table.mass, table.last, table.range.1, table.range.2,
    fun _ ht => table.tickets ht, words, x.trace, time, peak, pay.resume⟩
  intro i
  obtain ⟨raw, num, den⟩ := out.physical.fields i
  have eq := out.score i
  rw [pair, Int.toNat_natCast] at eq
  exact ⟨raw, num, den, eq, table.weight i, table.cell i, out.physical.entry.children i⟩

#print axioms ScoreRAM.tableText
#print axioms WeightJoin.packText
#print axioms WeighAll.fullText
#print axioms WeightJoin.text
#print axioms WeightJoin.program
#print axioms bridgeOps
#print axioms bridge
#print axioms buildText
#print axioms EndLeaf.text
#print axioms readText
#print axioms build_size
#print axioms read_size
#print axioms WeightJoin.clean
#print axioms WeightJoin.text_size
#print axioms cut_score
#print axioms runs
#print axioms of_input
#print axioms placed
#print axioms polynomial
#print axioms reader_runs
#print axioms reader_placed
#print axioms greedy_placed
#print axioms build_placed
#print axioms read_runs
#print axioms read_placed
#print axioms packed_layout
#print axioms packed_input
#print axioms kept_source
#print axioms Boundary.full_cut
#print axioms Boundary.singleton
#print axioms Boundary.different
#print axioms Boundary.dirty_execution
#print axioms release

end CVPRelease.ScaledWeights
