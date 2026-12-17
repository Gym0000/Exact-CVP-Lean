import ExactCVP.ReleaseSpineRAMTerminal

/-! # Nonzero placement with arbitrary prior contents, including the output area -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {m n a d b j k l L F : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open NextNorm (Untouched)
open WindowStep (testC testA testX testY test_rep test_full testData test_lengths)

def ports : Finset ℕ := {205,210,211,212,213,217}

/-- Install just the prescribed arguments and cache in otherwise arbitrary
RAM. In particular every word of the prospective output can be dirty. -/
theorem dirty_input (dirty : Memory) (high : 257 ≤ a) (pos : 0 < C.denominator)
    (d : ℕ) (p : Fraction) :
    ∃ u, Input a 0 C p u ∧ u 217 = (d : ℤ) ∧
      SameOutside (ports ∪ rg a (CacheRAM.cells n)) dirty u := by
  obtain ⟨v, input, keep⟩ := AdjCheck.dirty_input dirty high pos
  let u := (((((v.update 205 n).update 210 a).update 211 0).update 212 p.num).update 213 p.den).update 217 d
  have left (r : ℕ) (hr : r ∉ ports) : u r = v r := by
    simp only [ports, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [u, Finsupp.update_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
  have mat : CacheRAM.Materialized a C u := by
    apply cache_keep input.cache
    intro r lo _
    exact left r (by simp only [ports, Finset.mem_insert, Finset.mem_singleton]; omega)
  refine ⟨u, ⟨?_, ?_, ?_, ?_, ?_, mat⟩, ?_, ?_⟩
  all_goals simp [u, Finsupp.update_apply]
  intro r outside
  rw [Finset.mem_union, not_or] at outside
  rw [left r outside.1]
  simp only [ports, Finset.mem_insert, Finset.mem_singleton, mem_rg] at outside
  exact keep r (by omega) (by omega) (by omega)

/-- An arbitrary continuation may start immediately at the live return PC. -/
def fixtureHost (after : Program) := host (List.replicate 7 .halt) after

theorem fixture (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (lay : Layout a d n) (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (dirty : Memory) (after : Program) :
    let C := cache D X y
    ∃ entry z : State, entry.pc = 7 ∧ Input a 0 C p entry.mem ∧ entry.mem 217 = (d : ℤ) ∧
      SameOutside (ports ∪ rg a (CacheRAM.cells n)) dirty entry.mem ∧
      (∀ i ∈ rg d (6*(n+1)), entry.mem i = dirty i) ∧
      Placed a d (gsLengthSq A) s C p (fixtureHost after) entry z 237 := by
  intro C
  have scale : 0 < C.denominator := rep.pos
  obtain ⟨u, x, ptr, keep⟩ := dirty_input dirty lay.high scale d p
  let entry : State := {LinftySVP.Algorithm.init u with pc := 7}
  obtain ⟨z, _, go⟩ := placed (entry := entry) rep full lay pos val x ptr rfl
  refine ⟨entry, z, rfl, x, ptr, keep, fun i hi => keep i ?_,
    go _ (host_at (List.replicate 7 .halt) after) 237 le_rfl⟩
  have sep := lay.separate
  have high := lay.dest
  rw [mem_rg] at hi
  unfold apart at sep
  simp only [ports, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

/-- The destination starts at the very next word after the full
eleven-cell, nonminimal-scale cache. -/
theorem fixture_two (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (dirty : Memory) (after : Program) :
    ∃ entry z : State, entry.pc = 7 ∧ Input 257 0 testC p entry.mem ∧
      entry.mem 217 = 268 ∧ entry.mem 56 = dirty 56 ∧ entry.mem 57 = dirty 57 ∧
      (∀ i ∈ rg 268 18, entry.mem i = dirty i) ∧
      Placed 257 268 testData s testC p (fixtureHost after) entry z 237 := by
  have lay : Layout 257 268 2 := ⟨le_rfl, by decide, .inl (by decide)⟩
  obtain ⟨entry, z, pc, x, ptr, keep, dirtyOut, e⟩ :=
    fixture test_rep test_full lay pos val dirty after
  rw [test_lengths] at e
  refine ⟨entry, z, pc, x, ptr, keep _ ?_, keep _ ?_, dirtyOut, e⟩
  all_goals simp [ports]

/-- The counted empty search still produces one chronological record.
Here the cache follows the output, with no gap in between. -/
theorem rank_zero (dirty : Memory) (after : Program) (s : ℚ) (pos : 0 < s)
    (val : (p.num : ℚ) / p.den = s) :
    let P := fixtureHost after
    ∃ entry z : State, entry.pc = 7 ∧ entry.mem 205 = 0 ∧ entry.mem 217 = 257 ∧
      run P 35 entry = PMF.pure z ∧ z.pc = 237 ∧ z.halted = false ∧
      WordsAt z.mem 257 [0,p.num,p.den,0,0,1] ∧ z.mem 217 = 263 ∧ z.mem 218 = 1 ∧
      z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧ Untouched P entry 35 56 ∧
      Untouched P entry 35 57 ∧ z.mem 263 = entry.mem 263 := by
  intro P
  let A : Basis 0 0 := 0
  let t : Fin 0 → ℚ := 0
  have ind : LinearIndependent ℚ A.col := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i; exact Fin.elim0 i
  have lay : Layout 263 257 0 := ⟨by decide, le_rfl, .inr (by decide)⟩
  obtain ⟨entry, z, pc, x, ptr, keep, _, e⟩ :=
    fixture (GramRebase.original A t) ind lay pos val dirty after
  obtain ⟨_, cut, stop⟩ := Spine.plan_empty (gsLengthSq A) s 0
  obtain ⟨no₁, no₂, num, den, count, cursor, row⟩ := e.single stop
  let C := cache (Twice.inputDen A t) (GramScale.columns A t) (GramScale.rhs A t)
  have length : fuel (gsLengthSq A) s C p = 35 := by
    rw [fuel, singleton_plan stop, loopFuel_single, roundFuel, bodyFuel, selectFuel, armFuel, stop]
    rfl
  have path : run P 35 entry = PMF.pure z := by rw [← length]; exact e.span.run
  rw [record, empty_index, cut, stop] at row
  refine ⟨entry, z, pc, x.rank, ptr, path, by rw [e.pc, pc], e.awake, row, cursor, count,
    num.trans (keep _ ?_), den.trans (keep _ ?_), ?_, ?_, e.proof.path.frame _ ?_⟩
  · simp [ports]
  · simp [ports]
  · rw [← length]; exact no₁
  · rw [← length]; exact no₂
  · rw [singleton_plan stop, mem_writes, mem_bank, NextNorm.mem_writes, List.length_singleton]; decide

/-- Both original columns pass at the very first choice. Even with
noncanonical input the old optional pair is never tested or copied. -/
theorem immediate_stop (dirty : Memory) (after : Program) :
    let P := fixtureHost after
    ∃ entry z : State, entry.pc = 7 ∧ Input 257 0 testC ⟨36893488147419103232,2⟩ entry.mem ∧
      run P 985 entry = PMF.pure z ∧ z.pc = 237 ∧ z.halted = false ∧
      WordsAt z.mem 268 [0,36893488147419103232,2,1,2,1] ∧
      z.mem 217 = 274 ∧ z.mem 218 = 1 ∧ z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧
      Untouched P entry 985 56 ∧ Untouched P entry 985 57 ∧
      (∀ r, 274 ≤ r → r < 286 → z.mem r = dirty r) := by
  intro P
  let p : Fraction := ⟨36893488147419103232,2⟩
  let s : ℚ := 18446744073709551616
  obtain ⟨entry, z, pc, input, _, dirty₁, dirty₂, old, e⟩ :=
    fixture_two (p := p) (by unfold s; decide : 0 < s) (by norm_num [p, s]) dirty after
  let f := Spine.call testData 0 s 2
  have stop : f.result.variance = none := by unfold f s; decide
  have words : record f p = [0,36893488147419103232,2,1,2,1] := by unfold f p s; decide
  have length : fuel testData s testC p = 985 := by
    rw [fuel, singleton_plan stop, loopFuel_single, roundFuel, bodyFuel, armFuel, stop]
    have cost : selectFuel testData testC f p = 956 := by unfold f s p; decide
    rw [cost]
    rfl
  obtain ⟨no₁, no₂, num, den, count, cursor, row⟩ := e.single stop
  rw [← words, ← length]
  refine ⟨entry, z, pc, input, e.span.run, by rw [e.pc, pc], e.awake, row,
    cursor, count, num.trans dirty₁, den.trans dirty₂, no₁, no₂, fun r lo hi =>
      (e.proof.path.frame r ?_).trans (old r (by rw [mem_rg]; omega))⟩
  rw [singleton_plan stop, mem_writes, mem_bank, NextNorm.mem_writes]
  simp only [List.length_cons, List.length_nil, top]
  omega

#print axioms fixtureHost
#print axioms dirty_input
#print axioms rank_zero
#print axioms immediate_stop

end CVPRelease.SpineRAM
