import ExactCVP.ReleaseNextNormGcd

/-! # A full-suffix test and a single physical link between two placements -/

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

open WindowStep (testC testData test_rep test_full test_lengths)
open FasterSVP.GDD26.Lib.Binary (gcdIterations_step gcdIterations_zero)
open LinftySVP.Algorithm (run_add)

def tiny : ℚ := Pick.fraction 1 17179869184
def originalPair : Fraction := ⟨3,51539607552⟩

/-- The lower test at the first column passes at equality. There is
a proper nonzero cut, with a pivot at original index one. -/
theorem full_suffix_values :
    let xs := Pick.suffixData testData 0
    cut xs tiny 2 = 1 ∧ PickLoop.resultWords xs tiny 2 = [1,1,1,0,281474976710656] ∧
    fuel testC 0 originalPair xs tiny = 987 ∧
    Pick.afterCut xs tiny 2 (Pick.choose xs tiny 2) (cut xs tiny 2) = some 18446744073709551616 := by
  intro xs
  refine ⟨by unfold xs; decide, by unfold xs; decide, ?_, by unfold xs; decide⟩
  let ht : cut xs tiny 2 < 2-0 := by unfold xs; decide
  have count : WindowStep.fuel xs tiny 2 = 961 := by unfold xs; decide
  let r := raw testC 0 originalPair xs tiny ht
  have nz : r.den.natAbs ≠ 0 := by unfold r ht xs; decide
  have rem : r.num.natAbs % r.den.natAbs = 0 := by unfold r ht xs; decide
  rw [fuel, count, tailFuel, dite_eq_left ht]
  change 961 + armFuel r.num r.den = 987
  rw [armFuel_eq, gcdIterations_step _ _ nz, rem, gcdIterations_zero]

def linkedHost (after : Program) := testHost (reloadProgram 198 ++ (program 201 ++ after))

theorem linked_at (after : Program) :
    At (linkedHost after) 198 (reloadProgram 198) ∧ At (linkedHost after) 201 (program 201) := by
  have here := (At.self (List.replicate 7 (.halt : Instr) ++
    (program 7 ++ (reloadProgram 198 ++ (program 201 ++ after))))).right.right
  rw [List.length_replicate, program_length] at here
  have later := here.right.left
  rw [reload_length] at later
  exact ⟨here.left, later⟩

theorem full_suffix (dirty : Memory) (after : Program) :
    let P := linkedHost after
    let f := Spine.call testData 0 tiny 2
    ∃ entry z : State, entry.pc = 7 ∧ Input 257 0 testC originalPair entry.mem ∧
      (∀ r ∈ writes, entry.mem r = dirty r) ∧
      run P 987 entry = PMF.pure z ∧ z.pc = 198 ∧
      WordsAt z.mem 50 [1,1,1,0,281474976710656] ∧ z.mem 55 = 0 ∧
      z.mem 56 = 18446744073709551616 ∧ z.mem 57 = 1 ∧
      Placed 257 0 testC originalPair (Pick.suffixData testData 0) tiny P entry z 198 ∧
      Handoff testData tiny testC 71 f entry.mem z.mem := by
  intro P f
  have pos : 0 < tiny := by decide
  have val : (originalPair.num : ℚ) / originalPair.den = tiny := by
    rw [tiny, Pick.fraction_eq _ _ (by decide)]
    norm_num [originalPair]
  obtain ⟨entry, z, pc, _, input, keep, paid⟩ :=
    fixture dirty (reloadProgram 198 ++ (program 201 ++ after)) (by decide : 0 ≤ 2) pos val
  obtain ⟨_, words, count, value⟩ := full_suffix_values
  obtain ⟨zero, pair, _⟩ := paid.output.of_some value
  have mem : f ∈ Spine.plan testData tiny 2 := by
    obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp (Spine.head_plan testData tiny 2)
    rw [eq]
    exact List.mem_cons_self
  have fit : ∀ j, Spine.Fits 71 (testData j) := by
    intro j
    fin_cases j <;> constructor <;> decide
  have nonneg : ∀ j, 0 ≤ testData j := by intro j; fin_cases j <;> decide
  have pass := handoff (by decide : 0 < 2) nonneg pos fit (by constructor <;> decide)
    mem paid.output
  refine ⟨entry, z, pc, input, keep, ?_, ?_, ?_, zero, pair.num.trans (by decide),
    pair.den.trans (by decide), paid, pass⟩
  · rw [← count]; exact paid.execution.span.run
  · rw [paid.execution.pc, pc, text_size]
  · rw [← words]; exact paid.output.words.1

/-- No reset occurs between calls. After the three caller instructions
the second invocation starts at 201, sees the canonical pair, terminates
and leaves that same pair untouched. Both copies have arbitrary surrounding
code on the right, and the cache remains in place throughout. -/
theorem linked_calls (dirty : Memory) (after : Program) :
    let P := linkedHost after
    ∃ entry z ready last : State, entry.pc = 7 ∧ Input 257 0 testC originalPair entry.mem ∧
      run P 987 entry = PMF.pure z ∧ z.pc = 198 ∧ z.mem 51 = 1 ∧ z.mem 55 = 0 ∧
      run P 990 entry = PMF.pure ready ∧ ready.pc = 201 ∧
      SameOutside reloadWrites z.mem ready.mem ∧
      Input 257 1 testC ⟨18446744073709551616,1⟩ ready.mem ∧
      run P 1673 entry = PMF.pure last ∧ last.pc = 392 ∧ last.halted = false ∧
      last.mem 55 = 1 ∧ last.mem 56 = 18446744073709551616 ∧ last.mem 57 = 1 ∧
      Untouched P ready 683 56 ∧ Untouched P ready 683 57 ∧
      CacheRAM.Materialized 257 testC last.mem := by
  intro P
  obtain ⟨entry, z, pc, input, _, reach, site, _, flag, num, den, paid, pass⟩ :=
    full_suffix dirty after
  have eq : (Spine.call testData 0 tiny 2).finish = 1 := full_suffix_values.1
  have openCut : (Spine.call testData 0 tiny 2).finish < 2 := by omega
  obtain ⟨_, g, _, _, next⟩ := pass.proper openCut
  have offset : g.start = 1 := next.edge.start.trans eq
  have packEq : pack g.variance = ⟨18446744073709551616,1⟩ := by
    rw [← next.canonical, readPair, num, den]
  have low : z.mem 51 = 1 := paid.output.saved.lo.trans
    (congrArg Nat.cast full_suffix_values.1)
  obtain ⟨copy, again⟩ := linked_at after
  have code : At P z.pc (reloadProgram z.pc) := by rw [site]; exact copy
  have path := reload_exact (by decide) (by decide) (W := reloadWindow 2 71)
    (by change 256 < 258; decide) (WarmTargets.env_width (reloadWindow 2 71)) paid.output pass next
  obtain ⟨m, steps, fresh, fr, _⟩ := path
  obtain ⟨ready, mem, pos, live, go⟩ := steps z rfl
  subst m
  rw [offset, packEq] at fresh
  have pos' : ready.pc = 201 := by rw [pos, site]; rfl
  have use : At P ready.pc (program ready.pc) := by rw [pos']; exact again
  have copied : run P 990 entry = PMF.pure ready := by
    rw [show 990 = 987+3 from rfl, run_add, reach, PMF.pure_bind]
    exact (go P paid.execution.live code _ le_rfl).run
  obtain ⟨last, _, exec⟩ := placed (entry := ready) test_rep test_full (by decide)
    (by decide) (by decide : 1 ≤ 2) (by decide : (0:ℚ) < 18446744073709551616)
    (p := ⟨18446744073709551616,1⟩) (by norm_num) fresh (live paid.execution.live)
  have second := exec P use 392 (by rw [pos'])
  rw [test_lengths] at second
  obtain ⟨duration, bit, a, b, untouched⟩ := second.stopped (by decide)
  rw [show WindowStep.fuel (Pick.suffixData testData 1) 18446744073709551616 2 = 682
    by decide] at duration
  rw [duration] at untouched
  refine ⟨entry, z, ready, last, pc, input, reach, site, low, flag, copied, pos', fr,
    fresh, ?_, by rw [second.execution.pc, pos', text_size], second.execution.live, bit,
    a.trans ((fr 56 (by decide)).trans num), b.trans ((fr 57 (by decide)).trans den),
    untouched.1, untouched.2, second.output.input.resident⟩
  rw [show 1673 = 990+(682+1) from rfl, run_add, copied, PMF.pure_bind, ← duration]
  exact second.execution.span.run

#print axioms linkedHost
#print axioms full_suffix_values
#print axioms full_suffix
#print axioms linked_calls

end CVPRelease.NextNorm
