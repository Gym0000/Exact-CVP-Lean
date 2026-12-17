import ExactCVP.ReleaseRisePriceUniform

/-! # Boundary observations on the actual placed programs -/

namespace CVPRelease.RisePrice.Boundary

open RiseLoop
open LinftySVP.Algorithm (Program State Memory bits run)
open SpineLaw (terminal)
open SpineRAM (seed small large)
open WindowStep (test_rep test_full testC)
open ScalarBounds (signedBits)

/-- The fixture contains the negative, noncanonical pair -3 / (-3 * 2^64).
The maximum of the stored pairs is attained by this unreduced denominator. -/
theorem raw_max :
    let x := fixtureInput small seed
    signedBits x.seed.num = 3 ∧ signedBits x.seed.den = 67 ∧ x.fieldBits = 66 := by
  intro x
  have eq : x.frames = [SpineRAM.front,SpineRAM.pivot,SpineRAM.bottom] := three_frames
  refine ⟨by decide,by decide,?_⟩
  apply Nat.le_antisymm
  · have all {fs : List (Spine.Frame 2)} (e : fs = [SpineRAM.front,SpineRAM.pivot,SpineRAM.bottom])
        (i : Fin fs.length) : max (bits (SpineRAM.actual seed i.val fs[i.val]).num)
          (bits (SpineRAM.actual seed i.val fs[i.val]).den) ≤ 66 := by
      subst fs
      fin_cases i <;> decide
    exact Finset.sup_le (fun i _ => all eq i)
  · have size : bits seed.den = 66 := by decide
    rw [← size]
    unfold Input.fieldBits
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (⟨0,x.length.1⟩ : Fin x.frames.length)))
    exact le_max_right ..

theorem fixture_bounds (v : ℚ) (p : PickScan.Fraction)
    (raw : bits p.num ≤ 80 ∧ bits p.den ≤ 80) : Bounds (fixtureInput v p) 80 := by
  have cache : AdjCheck.cacheBits testC ≤ 80 := by
    apply AdjCheck.cacheBits_le.mpr
    constructor <;> intro i <;> fin_cases i <;> decide
  refine ⟨by decide,by decide,by change Nat.size 257 ≤ 80; decide,
    by change bits 3 ≤ 80; decide,by change Nat.size 263 ≤ 80; decide,?_,?_⟩
  · have len := (fixtureInput v p).length.2
    exact (Nat.size_le_size (show (fixtureInput v p).firstFree ≤ 292 from
      Nat.add_le_add_left (Nat.mul_le_mul_left 6 len) 274)).trans (by decide)
  · exact max_le cache (max_le (by decide : bits testC.denominator ≤ 80)
      (max_le raw.1 raw.2))

theorem fixture_cache (v : ℚ) (p : PickScan.Fraction) : CacheFor (fixtureInput v p) :=
  cacheFor_of_rep test_rep test_full rfl

/-- An exponential slot price, no allocation yet, arbitrary dirty registers
and continuation. The first request comes after the actual descent and pop. -/
theorem placed_request (dirty : Memory) (body after : Program) (k : ℕ) :
    let x := fixtureInput small seed
    let P := host body after
    ∃ s entry u : State, run P 3078 s = PMF.pure u ∧
      Request x P entry (2^k) 1 three_bound terminal u ∧
      Active x 0 80 0 1 three_bound terminal u ∧
      u.pc = 313 ∧ u.mem 168 = 1 ∧ free u.mem = 292 ∧
      childRank u.mem = 0 ∧ SpineBudget.rowLimit 2 0 = 24576 ∧
      GridSolve.allowed x.A 1 x.variance = false ∧
      (body.length.size ≤ 80 → RiseLoop.cost x body (2^k) entry.pc ≤ (2^k+1)*poly 80) := by
  intro x P
  obtain ⟨s,entry,u,_,pc,_,h,_,_,_,_,runU,loc,_,_,cursor,_,cnt,_,r⟩ :=
    first_call dirty body after (2^k)
  have w : Bounds x 80 := fixture_bounds small seed (by decide)
  have c : Conditions x entry 0 80 := ⟨h,fixture_cache small seed,w,by rw [pc]; decide,
    SpineBudget.Boundary.fixture_filter.1⟩
  have freeU : free u.mem = 292 := by rw [free,cursor]; rfl
  have first : x.firstFree = 292 := by
    rw [Input.firstFree, show x.frames = _ from three_frames]; rfl
  have a := active c r (g:=0) (by rw [freeU,first])
  refine ⟨s,entry,u,runU,r,a,loc,cnt,freeU,?_,by decide,
    SpineBudget.Boundary.fixture_filter.2,fun hl => RisePrice.cost_le h c.actual w c.pc hl _⟩
  rw [a.rank]
  exact h.last three_bound (by rw [three_frames]; rfl)

/-- With a full cut an installed halt is skipped. Both clock and cursor
bounds hold with zero price and zero space assigned to the slot. -/
theorem no_calls (dirty : Memory) (after : Program) :
    let x := fixtureInput large stopSeed
    let P := host [.halt] after
    ∃ entry z : State, run P 37 entry = PMF.pure z ∧
      Priced x P [.halt] entry 0 80 0 0 (PMF.pure ⟨terminal,z,37⟩) ∧
      z.time ≤ entry.time + poly 80 ∧ free z.mem = 280 ∧ z.mem 168 = 1 ∧ z.pc = 315 := by
  intro x P
  obtain ⟨_,entry,z,_,pc,_,_,_,_,go,_,ret,_,_,cursor,baseZ,cnt,_,complete⟩ :=
    skip_halt dirty after
  have c : Conditions x entry 0 80 :=
    ⟨complete.start,fixture_cache large stopSeed,fixture_bounds large stopSeed (by decide),
      by rw [pc]; decide,decide_eq_true (Nat.zero_le _)⟩
  have f : free z.mem = 280 := by rw [free,cursor]; rfl
  have p : Priced x P [.halt] entry 0 80 0 0 (PMF.pure ⟨terminal,z,37⟩) := by
    refine ⟨c,by decide,complete,RisePrice.cost_le c.start c.actual c.bounds c.pc (by decide) 0,?_⟩
    intro e he
    rw [PMF.mem_support_pure_iff] at he
    subst e
    change 265 ≤ base z.mem ∧ free z.mem ≤ x.firstFree + _*0
    rw [base,baseZ,f,Nat.mul_zero,Nat.add_zero]
    exact ⟨by decide, by
      have := x.length.1
      change 280 ≤ 274 + 6*x.frames.length
      omega⟩
  have time := (p.receipt (e:=⟨terminal,z,37⟩) ((PMF.mem_support_pure_iff ..).mpr rfl)).time
  rw [Nat.one_mul] at time
  exact ⟨entry,z,go,p,time,f,cnt,ret⟩

#print axioms raw_max
#print axioms fixture_bounds
#print axioms placed_request
#print axioms no_calls
end CVPRelease.RisePrice.Boundary
