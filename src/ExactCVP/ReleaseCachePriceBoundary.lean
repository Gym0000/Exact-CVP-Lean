import ExactCVP.ReleaseCachePriceBatch

/-! # Arithmetic and placed boundary checks -/

namespace CVPRelease.CachePrice.Boundary

open LinftySVP.Algorithm (Memory State Program run bits)
open RSA.RAM.Lib (WordsAt)
open GramCore (Data Column)
open Spec (Basis)
open GramRebase (cache)
open CVPBase (gsLengthSq)
open SpineRAM (seed small fixtureHost)
open WindowStep (testX testY testA testC testData)

/-- The normalized denominator is one bit too short for the stored word.
With a rank-zero cache the difference is visible in the actual maximum. -/
theorem unreduced :
    let C := cache 1 (0 : Data 0 0) (0 : Column 0)
    Seed 66 seed small ∧ ¬ Raw 65 seed ∧ Raw 65 (NextNorm.pack small) ∧
    bits seed.num = 2 ∧ bits seed.den = 66 ∧
    WindowStep.inputBits C seed = 66 ∧ WindowStep.inputBits C (NextNorm.pack small) = 65 := by
  refine ⟨⟨⟨by decide,by decide⟩,by decide,SpineRAM.seed_value⟩,
    fun h => (by decide : ¬ bits seed.den ≤ 65) h.den,⟨by decide,by decide⟩,
    by decide,by decide,by decide,by decide⟩

theorem empty_sizes : Sizes 0 (0 : Data 0 0) 0 0 :=
  ⟨le_rfl,le_rfl,basisBits_iff.mpr ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,le_rfl⟩

/-- The purely numerical result permits zero dimensions, zero signed
fields, an invalid zero denominator, and an offset beyond the rank. -/
theorem empty (k : ℕ) :
    LayerCache.price 0 (0 : Data 0 0) 0 0 0 ≤ layerFee 0 ∧
    LayerCache.next 0 0 0 k = 1 ∧
    SpineRAM.timeBound 0 (WindowStep.inputBits (cache 0 (0 : Data 0 0) 0) ⟨0,0⟩)
      (SpineRAM.address 0 0 0 0) ≤ spineFee 0 ∧
    SpineRAM.top 0 (Spine.plan (fun _ : Fin 0 => (0 : ℚ)) 0 0).length = 6 := by
  refine ⟨empty_sizes.price (by decide) (by decide),?_,
    empty_sizes.time ⟨by decide,by decide⟩ (by decide) (by decide) (by decide),?_⟩
  · simp [LayerCache.affine, LayerCache.increment, CacheRAM.cells]
  · rw [(Spine.plan_empty ..).1]; rfl

/-- There is no full-rank hypothesis hidden in the scalar theorem. -/
theorem dependent :
    let X : Data 1 3 := ![![2],![2],![-7]]
    let y : Column 1 := ![-3]
    (GramCore.run X y 3).denom = 0 ∧
    WindowStep.inputBits (cache (-6) X y) ⟨-6,-6⟩ ≤ fields 3 ∧
    LayerCache.price 7 X y (-6) 7 ≤ layerFee 3 := by
  intro X y
  have data : Sizes 3 X y (-6) := ⟨by decide,le_rfl,by unfold X y; decide,by decide⟩
  exact ⟨by unfold X y; decide,data.inputBits ⟨by decide,by decide⟩,
    data.price (by decide) (by decide)⟩

open LayerCache.Boundary (cols vec)

theorem rectangle : Instance 9 cols vec 2 LayerCache.Boundary.basis LayerCache.Boundary.point :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,LayerCache.Boundary.rep,LayerCache.Boundary.full⟩

/-- Every power of two beyond the low bank. The price polynomial takes
j+1 as its argument, while the increment is exactly 26 words. -/
theorem high_cursor (j : ℕ) (hj : 9 ≤ j) :
    LayerCache.price (2^j) cols vec 2 1 ≤ layerFee (j+1) ∧
    LayerCache.next (2^j) 3 2 1 = 2^j + 26 ∧
    (LayerCache.next (2^j) 3 2 1).size ≤ cursorBits (j+1) ∧
    SpineRAM.timeBound 2 (WindowStep.inputBits (cache 2 cols vec) ⟨-6,-6⟩)
      (SpineRAM.address 265 (2^j) 2 231) ≤ spineFee (j+1) := by
  have h := rectangle.toSizes.mono (Nat.le_succ_of_le hj)
  have front : (2^j : ℕ).size ≤ j+1 := Nat.size_pow.le
  have r : Raw 9 ⟨-6,-6⟩ := ⟨by decide,by decide⟩
  have w : 9 ≤ j+1 := by omega
  exact ⟨h.price front ((by decide : Nat.size 1 ≤ 9).trans w),LayerCache.affine ..,
    layer_bits h.rows h.rank front 1,h.time (r.mono w) ((by decide : Nat.size 265 ≤ 9).trans w)
      front ((by decide : Nat.size 231 ≤ 9).trans (by omega))⟩

/-- One old memory works at all three cuts. The input scale two is
nonminimal and the full cut still carries a target outside the span. -/
theorem dirty_layer (v : Memory) (k : ℕ) (hk : k ≤ 2) :
    let s := LayerCache.Boundary.initial v k
    ∃ z, LayerRun 9 265 300 cols vec 2 k LayerCache.Boundary.host s z ∧
      z.mem 185 = (if k = 0 then 338 else if k = 1 then 326 else 316) ∧
      z.mem 299 = v 299 ∧ z.mem 338 = v 338 ∧
      (k = 1 → z.mem 181 = 8 ∧ z.mem 322 = -960) ∧
      (k = 2 → z.mem 186 = 0 ∧ z.mem 315 = z.mem 181) := by
  intro s
  obtain ⟨z,h⟩ := layer rectangle (by decide) (by change Nat.size 1 ≤ 9; decide)
    LayerCache.Boundary.layout (LayerCache.Boundary.input v k) hk rfl (LayerCache.Boundary.code v k)
  have out := h.execution.result
  have endp : LayerCache.next 300 3 2 k ≤ 338 := by interval_cases k <;> decide
  have prior := h.old 299 (by decide) (by decide)
  have after := h.frame 338 (by rw [LayerCache.writes,LayerCache.mem_region]; omega)
  refine ⟨z,h,?_,prior.trans ?_,after.trans ?_,?_,?_⟩
  · rw [out.ports.cursor]
    interval_cases k <;> decide
  · change LayerCache.Boundary.start v k 299 = _
    simp [LayerCache.Boundary.start, Finsupp.update_apply]
  · change LayerCache.Boundary.start v k 338 = _
    simp [LayerCache.Boundary.start, Finsupp.update_apply]
  · rintro rfl
    exact ⟨out.ports.den.trans (by decide),(out.materialized.target 0).trans (by decide)⟩
  · rintro rfl
    exact ⟨out.ports.rank, out.materialized.den.trans out.ports.den.symm⟩

/-- Empty rank, dirty destination before the cache, arbitrary continuation.
The actual signed fields appear unchanged even on the 35-tick path. -/
theorem terminal (dirty : Memory) (after : Program) :
    let A : Basis 0 0 := 0
    let C := LevelReuse.prepare A 0
    ∃ s z, SpineRun 66 263 257 237 A small C seed (fixtureHost after) s z ∧
      run (fixtureHost after) 35 s = PMF.pure z ∧ z.mem 217 = 263 ∧
      z.mem 258 = -3 ∧ z.mem 259 = -55340232221128654848 ∧
      (∀ i, 257 ≤ i → i < 263 → s.mem i = dirty i) := by
  intro A C
  have ind : LinearIndependent ℚ A.col := linearIndependent_empty_type
  have pos : 0 < small := by decide
  have lay : SpineRAM.Layout 263 257 0 := ⟨by decide,le_rfl,.inr (by decide)⟩
  obtain ⟨s,z,_,_,_,_,old,e⟩ := SpineRAM.fixture (GramRebase.original A 0) ind lay pos
    SpineRAM.seed_value dirty after
  have width := (canonical (b := 66) ind (t := 0) (by unfold A; decide)).inputBits unreduced.1.toRaw
  have path := spine_of_placed (by decide : 0 ≤ 66) width
    (by decide : Nat.size 263 ≤ 66) (by decide : Nat.size 257 ≤ 66)
    (by decide : Nat.size 237 ≤ 66+9) pos e
  have len : SpineRAM.fuel (gsLengthSq A) small C seed = 35 := by
    exact e.proof.instruction_count.trans (ite_eq_left rfl)
  have ret := path.paid.returned
  rw [len] at ret
  have cur := path.cursor
  rw [(Spine.plan_empty ..).1] at cur
  exact ⟨s,z,path,ret,cur,congrArg PickScan.Fraction.num path.first,
    congrArg PickScan.Fraction.den path.first,fun i lo hi => old i (by rw [RSA.RAM.Lib.Compose.mem_rg]; omega)⟩

/-- A maximal-length two-dimensional descent with a zero first cut and
a nonminimal cache multiplier. Its signed, unreduced seed survives. -/
theorem three (dirty : Memory) (after : Program) :
    ∃ s z, SpineRun 66 257 268 237 testA small testC seed (fixtureHost after) s z ∧
      run (fixtureHost after) 2717 s = PMF.pure z ∧ z.pc = 237 ∧
      WordsAt z.mem 268 [0,-3,-55340232221128654848,1,0,0] ∧
      WordsAt z.mem 274 [0,1,64,1,1,0] ∧
      WordsAt z.mem 280 [1,18446744073709551616,1,1,1,1] ∧
      (z.mem 217).toNat - 268 = 18 ∧ (∀ i ∈ RSA.RAM.Lib.rg 268 18, s.mem i = dirty i) := by
  have h := unreduced.1
  have data : Sizes 66 testX testY 3 := ⟨by decide,by decide,by decide,by decide⟩
  obtain ⟨s,z,pc,_,_,_,_,old,e⟩ := SpineRAM.fixture_two h.positive h.value dirty after
  obtain ⟨row₁,row₂,row₃,last,_⟩ := SpineRAM.three_rows e.proof.output
  rw [← WindowStep.test_lengths] at e
  have path := spine_of_placed data.rank (data.inputBits h.toRaw) (by decide : Nat.size 257 ≤ 66)
    (by decide : Nat.size 268 ≤ 66) (by decide : Nat.size 237 ≤ 66+9) h.positive e
  have ret := e.span.run
  rw [WindowStep.test_lengths,SpineRAM.three_time] at ret
  exact ⟨s,z,path,ret,by rw [e.pc,pc],row₁,row₂,row₃,by rw [last]; decide,old⟩

#print axioms unreduced
#print axioms empty
#print axioms dependent
#print axioms high_cursor
#print axioms dirty_layer
#print axioms terminal
#print axioms three

end CVPRelease.CachePrice.Boundary
