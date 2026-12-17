import ExactCVP.ReleaseLayerPriceTests
import ExactCVP.ReleaseLayerPriceInstall

/-! # Nonzero old words throughout the destination and past its end -/

namespace CVPRelease.LayerPrice.Tests

open LinftySVP.Algorithm (Memory State run init)
open GramRebase (cache)

/-- Arbitrary old signed words, even at each destination of the two
builders. The assignment to 288 is a sentinel just outside the block. -/
noncomputable def reused (old : Memory) (junk : ℤ) : State :=
  let m : Memory := Finsupp.onFinset (Finset.range 289)
    (fun i => if i < 289 then (if i < 270 then word old 1 2 i else junk) else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra bad; simp [bad] at hi)
  {init m with pc := 3, time := 73, peak := 0}

theorem dirty_entry (old : Memory) (junk : ℤ) :
    Resident args X y 2 263 265 1 (rows 1 2) seed (reused old junk) ∧
    CacheRAM.Materialized 258 (cache 2 X y) (reused old junk).mem := by
  constructor
  · refine ⟨⟨by decide,by decide⟩,rfl,le_rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨by decide,by decide,by decide,by decide⟩,?_,?_,rfl⟩
    · intro c hc i
      fin_cases i
      interval_cases c <;> rfl
    · intro _ j
      exact Fin.elim0 j
  · refine ⟨?_,?_,?_,?_,rfl,by decide⟩
    · intro i j
      fin_cases i
      fin_cases j
      rfl
    all_goals intro i; fin_cases i; rfl

theorem dirty_run (old : Memory) (junk : ℤ) :
    let s := reused old junk
    (∀ q, 270 ≤ q → q ≤ 288 → s.mem q = junk) ∧
    ∃ z j, run host j s = PMF.pure z ∧ z.pc = 763 ∧ z.mem 113 = 288 ∧ z.mem 146 = 288 ∧
      z.time ≤ 73 + 3 * R (expanded 10) ∧
      (∀ i ≤ j, ∀ u ∈ (run host i s).support, u.mem 269 = old 269 ∧ u.mem 288 = junk) := by
  intro s
  have before (q : ℕ) (lo : 270 ≤ q) (hi : q ≤ 288) : s.mem q = junk := by
    change (if q < 289 then (if q < 270 then word old 1 2 q else junk) else 0) = _
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  have pos : (0:ℚ) < 3/2 := by norm_num
  have eq : (seed.num:ℚ)/seed.den = 3/2 := by norm_num [seed]
  obtain ⟨entry,cells⟩ := dirty_entry old junk
  have h := ctx (k := 1) le_rfl 2
  have b := derive h entry layer.rep layer.full (controls le_rfl) layer.data
  obtain ⟨_,_,z,j,_,_,_,_,_,_,_,law,pc,time,_,out,_,fr⟩ :=
    placed_dirty (P := host) h entry rfl cells layer.rep layer.full pos eq b site
  refine ⟨before,z,j,law,pc,out.next,out.free,time,?_⟩
  intro i hi u hu
  exact ⟨fr i hi u hu 269 (by decide) (.inl (by decide)),
    fr i hi u hu 288 (by decide) (.inr le_rfl)⟩

#print axioms dirty_entry
#print axioms dirty_run
end CVPRelease.LayerPrice.Tests
