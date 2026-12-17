import ExactCVP.ReleaseGridFilterBoundary

/-! # Relocated dirty-memory tests for duplicate and unreduced widths -/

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

open WindowStep (testA testC test_rep test_full)

/-- The first and third records are identical, and the middle record
is a different encoding of the same rational width. -/
def sample : List Width := [(3,2),(6,4),(3,2)]

theorem sample_positive : Positive sample := by
  intro q h
  simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

def host (before after : Program) := before ++ (dualProgram before.length ++ after)

theorem host_at (before after : Program) :
    At (host before after) before.length (dualProgram before.length) := by
  have h := (At.self (host before after)).right.left
  rw [Nat.zero_add] at h
  exact h

/-- Rank two, nonminimal integral scale three, cache at 257, grid
immediately after the cache, no initialized destination or workspace.
Cold takes every record. Hot still visits all three and rejects each. -/
theorem duplicate_run (dirty : Memory) (before after : Program) :
    let P := host before after
    ∃ s z, s.pc = before.length ∧ s.halted = false ∧ Input 257 testC 268 274 0 sample s.mem ∧
      (∀ i, 274 ≤ i → s.mem i = dirty i) ∧ s.mem 256 = dirty 256 ∧
      DualPlaced 257 testC testA 268 274 0 1 sample P s z (before.length+320) ∧
      run P (dualSteps testA 0 1 sample) s = PMF.pure z ∧
      z.pc = before.length+320 ∧ z.halted = false ∧
      WordsAt z.mem 274 [3,2,6,4,3,2] ∧ z.mem 122 = 274 ∧ z.mem 123 = 3 ∧
      coldRead z.mem = [3/2,3/2,3/2] ∧ z.mem 119 = 280 ∧ z.mem 115 = 0 ∧
      readback z.mem = [] ∧ z.mem 212 = 280 ∧ z.mem 280 = dirty 280 := by
  intro P
  obtain ⟨u, h, hot, keep⟩ := dirty_input dirty 257 le_rfl testC (by decide) 0 1 sample
  let s : State := { LinftySVP.Algorithm.init u with pc := before.length }
  have layout : Layout 257 268 274 2 sample.length := ⟨le_rfl, by decide, by decide, by decide⟩
  obtain ⟨z, runAll⟩ := dual_placed (s := s) test_rep test_full (by decide) layout sample_positive
    h hot rfl
  have paid := runAll P (host_at before after) _ le_rfl
  have first := paid.result.cold
  have out := paid.result.hot
  have endCold : dest testA 274 0 sample = 280 := by rw [dest, zero_depth]; rfl
  have endHot : accepted testA 1 sample = [] := too_deep _ _ (by decide)
  have mem (i : ℕ) (hi : 274 ≤ i) : s.mem i = dirty i :=
    keep i (by simp; omega) (.inr hi)
  have high : dest testA (dest testA 274 0 sample) 1 sample ≤ 280 := by
    rw [endCold, dest, endHot]; decide
  have last := paid.preserved (v := z) le_rfl (by
    rw [paid.execution.span.run]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl) 280 (.inr (.inr (.inr high)))
  refine ⟨s,z,rfl,rfl,h,mem,keep 256 (by decide) (.inl (by decide)),paid,
    paid.execution.span.run,paid.execution.pc,paid.execution.live,?_,first.base,?_,?_,?_,?_,?_,?_,
    last.trans (mem 280 (by decide))⟩
  · have table := first.table
    rw [zero_depth] at table
    exact table
  · rw [first.count,zero_depth]; rfl
  · rw [coldRead, first.base, first.count, Int.toNat_natCast, Int.toNat_natCast,
      read_pack first.table, zero_depth]
    norm_num [sample, GridSolve.decode_eq]
  · rw [out.start, endCold]; rfl
  · rw [out.count, endHot]; rfl
  · rw [readback, out.count, endHot]; rfl
  · rw [out.frontier, endCold, endHot]; rfl

#print axioms host
#print axioms duplicate_run

end CVPRelease.GridFilter
