import ExactCVP.ReleaseSpineRAMZeroCut

/-! # Three complete visits to one placed loop and two actual reloads -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WindowStep (Input)
open PickScan (Fraction)
open NextNorm (pack)

variable {v : Memory} {entry z : State} {P : Program}

open WindowStep (testC testData)
open NextNorm (Untouched)

theorem three_edges : Spine.Follows front pivot ∧ Spine.Follows pivot bottom := by
  have tr := Spine.plan_trace (xs := testData) (le_refl 2)
    (by intro i; fin_cases i <;> decide) (by decide : 0 < small)
  rw [three_plan] at tr
  exact ⟨tr.chain.getElem 0 (by decide), tr.chain.getElem 1 (by decide)⟩

theorem three_rows (out : Output 257 268 testData small testC seed v) :
    WordsAt v 268 [0,-3,-55340232221128654848,1,0,0] ∧
    WordsAt v 274 [0,1,64,1,1,0] ∧ WordsAt v 280 [1,18446744073709551616,1,1,1,1] ∧
    v 217 = 286 ∧ v 218 = 3 := by
  have h := out.rows
  rw [three_plan] at h
  rw [← front_values.2.2, ← pivot_values.2.2, ← bottom_values.2.2]
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide),
    by rw [out.cursor, three_plan]; rfl, by rw [out.count, three_plan]; rfl⟩

/-- The physical ABI at the exact return moments for both proper calls. -/
theorem three_visits (e : Placed 257 268 testData small testC seed P entry z 237)
    (pc : entry.pc = 7) :
    ∃ r₀ r₁ h₁ h₂ h₃ : State,
      run P 977 entry = PMF.pure r₀ ∧ r₀.pc = 229 ∧ r₀.mem 51 = 0 ∧
      r₀.mem 56 = 1 ∧ r₀.mem 57 = 64 ∧
      run P 984 entry = PMF.pure h₁ ∧ h₁.pc = 9 ∧
      Input 257 0 testC ⟨1,64⟩ h₁.mem ∧
      run P 1999 entry = PMF.pure r₁ ∧ r₁.pc = 229 ∧ r₁.mem 51 = 1 ∧
      run P 2006 entry = PMF.pure h₂ ∧ h₂.pc = 9 ∧
      Input 257 1 testC ⟨18446744073709551616,1⟩ h₂.mem ∧
      run P 2714 entry = PMF.pure h₃ ∧ h₃.pc = 9 ∧ h₃.mem 219 = 0 ∧
      Untouched P h₂ 711 56 ∧ Untouched P h₂ 711 57 := by
  have calls := e.timeline.calls
  rw [three_plan] at calls
  obtain ⟨h₀, h₁, reach₀, pc₀, one, end₀, _⟩ := calls 0 (by decide)
  obtain ⟨h₁', h₂, reach₁, pc₁, two, end₁, _⟩ := calls 1 (by decide)
  obtain ⟨h₂', h₃, reach₂, pc₂, three, end₂, _⟩ := calls 2 (by decide)
  obtain rfl : h₁ = h₁' := ExpLoop.same_state (end₀.symm.trans reach₁)
  obtain rfl : h₂ = h₂' := ExpLoop.same_state (end₁.symm.trans reach₂)
  change Visit _ _ _ _ _ _ _ _ front seed _ _ _ _ at one
  change Visit _ _ _ _ _ _ _ _ pivot (pack pivot.variance) _ _ _ _ at two
  change Visit _ _ _ _ _ _ _ _ bottom (pack bottom.variance) _ _ _ _ at three
  obtain ⟨ready₁, r₀, ret₀, reload₀⟩ := one.next pivot three_edges.1
  obtain ⟨ready₂, r₁, ret₁, reload₁⟩ := two.next bottom three_edges.2
  obtain ⟨off, _, _, no⟩ := three.last bottom_values.2.1
  rw [three_counts.2.2] at no
  have enter : run P 2 entry = PMF.pure h₀ := reach₀
  have first : run P 984 entry = PMF.pure h₁ := by
    have path := one.span.run
    rw [three_counts.1] at path
    exact join_run enter path
  have second : run P 2006 entry = PMF.pure h₂ := by
    have path := two.span.run
    rw [three_counts.2.1] at path
    exact join_run first path
  have third : run P 2714 entry = PMF.pure h₃ := by
    have path := three.span.run
    rw [three_counts.2.2] at path
    exact join_run second path
  have num := congrArg Fraction.num reload₀.pair
  have den := congrArg Fraction.den reload₀.pair
  have time₀ : reloadTime testData testC front seed = 975 := by
    rw [reloadTime, selectFuel, front_time]; rfl
  have time₁ : reloadTime testData testC pivot (pack pivot.variance) = 1015 := by
    rw [reloadTime, selectFuel, pivot_time]; rfl
  have src₀ := join_run enter reload₀.reach
  have src₁ := join_run first reload₁.reach
  rw [time₀] at src₀
  rw [time₁] at src₁
  refine ⟨r₀, r₁, h₁, h₂, h₃, src₀, by rw [reload₀.pc, pc₀, pc], ?_,
    num.trans (by decide), den.trans (by decide), first, by rw [pc₁,pc], ?_,
    src₁, by rw [reload₁.pc, pc₁, pc], ?_, second, by rw [pc₂,pc], ?_,
    third, by rw [three.pc, pc₂, pc], off, no⟩
  · exact reload₀.cut.trans (by decide)
  · exact ready₁.input
  · exact reload₁.cut.trans (by decide)
  · exact ready₂.input

/-- An existential full run with arbitrary initial scratch, including
all eighteen output cells. The call and reload sites are shared. -/
theorem zero_cut (dirty : Memory) (after : Program) :
    let P := fixtureHost after
    ∃ entry z : State, entry.pc = 7 ∧ entry.halted = false ∧
      Input 257 0 testC seed entry.mem ∧ entry.mem 217 = 268 ∧
      (∀ i ∈ rg 268 18, entry.mem i = dirty i) ∧
      At P 18 (NextNorm.program 18) ∧ At P 229 (NextNorm.reloadProgram 229) ∧
      run P 2717 entry = PMF.pure z ∧ z.pc = 237 ∧ z.halted = false ∧
      WordsAt z.mem 268 [0,-3,-55340232221128654848,1,0,0] ∧
      WordsAt z.mem 274 [0,1,64,1,1,0] ∧
      WordsAt z.mem 280 [1,18446744073709551616,1,1,1,1] ∧
      z.mem 217 = 286 ∧ z.mem 218 = 3 ∧
      readBackwards 2 z.mem = [bottom,pivot,front] ∧
      Placed 257 268 testData small testC seed P entry z 237 := by
  intro P
  obtain ⟨entry, z, pc, input, ptr, _, _, old, e⟩ :=
    fixture_two (by decide : 0 < small) seed_value dirty after
  have code := sites e.here
  rw [pc] at code
  obtain ⟨row₀, row₁, row₂, cursor, count⟩ := three_rows e.proof.output
  have go := e.span.run
  rw [three_time] at go
  have read := (e.proof.output.readback e.proof.chain seed_value).2
  rw [three_plan] at read
  exact ⟨entry, z, pc, e.live, input, ptr, old, code.1, code.2, go, by rw [e.pc, pc],
    e.awake, row₀, row₁, row₂, cursor, count, read, e⟩

/-- Equality at the first lower threshold is accepted. The full-scale
cache has denominator three, and the supplied seed is 3 / (3 · 2³⁴).
The first proper cut therefore advances the offset immediately. -/
theorem threshold (dirty : Memory) (after : Program) :
    let P := fixtureHost after
    ∃ entry z : State, entry.pc = 7 ∧ Input 257 0 testC NextNorm.originalPair entry.mem ∧
      run P 1729 entry = PMF.pure z ∧ z.pc = 237 ∧ z.halted = false ∧
      WordsAt z.mem 268 [0,3,51539607552,1,1,0] ∧
      WordsAt z.mem 274 [1,18446744073709551616,1,1,1,1] ∧
      readSuccessor z.mem 268 = some ⟨18446744073709551616,1⟩ ∧
      readSuccessor z.mem 274 = none ∧ z.mem 217 = 280 ∧ z.mem 218 = 2 ∧
      (∀ r, 280 ≤ r → r < 286 → z.mem r = dirty r) := by
  intro P
  let f := Spine.call testData 0 NextNorm.tiny 2
  let p := NextNorm.originalPair
  have val : (p.num : ℚ) / p.den = NextNorm.tiny := by
    rw [NextNorm.tiny, Pick.fraction_eq _ _ (by decide)]
    norm_num [p, NextNorm.originalPair]
  have step : f.finish = 1 ∧ f.result.variance = some large ∧
      record f p = [0,3,51539607552,1,1,0] := by unfold f p; decide
  have eq : Spine.plan testData NextNorm.tiny 2 = [f,bottom] := by
    rw [Spine.plan, Spine.run]
    change f :: (match f.result.variance with
      | none => []
      | some q => Spine.run testData 2 2 f.finish q) = _
    rw [step.2.1, step.1]
    change f :: Spine.run testData 2 (1+1) 1 large = _
    rw [Spine.run]
    change f :: bottom :: (match bottom.result.variance with
      | none => []
      | some q => Spine.run testData 2 1 bottom.finish q) = _
    rw [bottom_values.2.1]
  have cost : callFuel testData testC f p = 987 := NextNorm.full_suffix_values.2.2.1
  have count : fuel testData NextNorm.tiny testC p = 1729 := by
    rw [fuel, eq, loopFuel_cons, loopFuel_single, three_counts.2.2, roundFuel, bodyFuel,
      armFuel, step.2.1, selectFuel, cost]
    rfl
  obtain ⟨entry, z, pc, x, _, _, _, old, e⟩ :=
    fixture_two (by decide : 0 < NextNorm.tiny) val dirty after
  have h := e.proof.output
  have rows := h.rows
  have tr := e.proof.chain
  rw [eq] at rows tr
  have first := rows.successor tr 0 (by decide)
  have last := rows.successor tr 1 (by decide)
  change readSuccessor z.mem 268 = f.result.variance.map pack at first
  change readSuccessor z.mem 274 = bottom.result.variance.map pack at last
  rw [step.2.1] at first
  rw [bottom_values.2.1] at last
  rw [← count, ← step.2.2, ← bottom_values.2.2]
  refine ⟨entry, z, pc, x, e.span.run, by rw [e.pc, pc], e.awake,
    rows 0 (by decide), rows 1 (by decide), first, last, by rw [h.cursor, eq]; rfl,
    by rw [h.count, eq]; rfl, fun r lo hi =>
      (e.proof.path.frame r ?_).trans (old r (by rw [mem_rg]; omega))⟩
  rw [eq, mem_writes, mem_bank, NextNorm.mem_writes]
  simp only [List.length_cons, List.length_nil, top]
  omega

#print axioms threshold
#print axioms zero_cut
#print axioms three_edges
#print axioms three_rows
#print axioms three_visits

end CVPRelease.SpineRAM
