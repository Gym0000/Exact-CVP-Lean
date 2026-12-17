import ExactCVP.ReleaseBranchRoute

/-! # Boundary and schedule tests of the physical decision procedure -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

variable {W : Window} {m : Memory} {n : ℕ} {c : Schedule}

/-- The schedule component for triangle savings has no influence on the decision. -/
theorem main_congr_q {d : Schedule} (h : c.q = d.q) (n : ℕ) :
    Regime.main c n = Regime.main d n := by
  simp only [Regime.main, cold, labels, hot, h]
  rfl

/-- Pull all three floors across the cold-size test. This gives an
independent symbolic pass condition expressed directly in the input words. -/
theorem pass_iff (qmin : 100000 ≤ c.q) (n : ℕ) :
    Regime.main c n = true ↔ 4 ≤ n ∧ 28 ≤ logarithm n ∧ 8 ≤ pad n ∧
      8*(height n + 1)*100000*100000*c.q ≤ n ∧
      (2*height n+1)*height n+4 ≤ pad n := by
  rw [main_iff, cold, labels, hot, Nat.le_div_iff_mul_le (by decide : 0 < 100000),
    Nat.le_div_iff_mul_le (by decide : 0 < 100000), Nat.le_div_iff_mul_le (by omega : 0 < c.q)]

/-- Rank zero has an empty bit length and zero padding, and the zero arm
bypasses the entire arithmetic block. -/
theorem test_zero (c : Schedule) :
    logarithm 0 = 0 ∧ pad 0 = 0 ∧ Regime.main c 0 = false := by
  exact ⟨rfl, rfl, by simp [Regime.main]⟩

theorem test_four (qmin : 100000 ≤ c.q) (rank : m 200 = 4) (q : m 201 = (c.q : ℤ)) :
    Runs (window 4 c.q) branchText m (ticks 4) writes (fun u =>
      u 30 = 0 ∧ u 31 = 3 ∧ u 32 = 2 ∧ u 33 = 1944) := by
  apply (run_fixed (n := 4) qmin rank q).result
  intro u _ r
  have v := r.positive (by decide)
  exact ⟨r.zero_iff.mpr (by simp [Regime.main, show logarithm 4 = 3 by decide]),
    v.log, v.padding, v.level⟩

theorem test_five (qmin : 100000 ≤ c.q) (rank : m 200 = 5) (q : m 201 = (c.q : ℤ)) :
    Runs (window 5 c.q) branchText m (ticks 5) writes (fun u =>
      u 30 = 0 ∧ u 31 = 4 ∧ u 32 = 2 ∧ u 33 = 6144) := by
  apply (run_fixed (n := 5) qmin rank q).result
  intro u _ r
  have v := r.positive (by decide)
  exact ⟨r.zero_iff.mpr (by simp [Regime.main, show logarithm 5 = 4 by decide]),
    v.log, v.padding, v.level⟩

/-- Two consecutive ranks straddle equality in the last test. -/
theorem cutoff_edge :
    let a := 27374607405953508295
    let need := (2*height a+1)*height a+4
    height (a-1) = height a ∧ pad (a-1) + 1 = need ∧ pad a = need := by decide

/-- At this rank increasing q by one past the stated bound changes
the decision. The bound is obtained by reversing the three floors. -/
theorem large_iff (qmin : 100000 ≤ c.q) :
    Regime.main c (2^128) = true ↔ c.q ≤ 639999117340261071 := by
  rw [pass_iff qmin]
  have h : height (2^128) = 6646149144 := by decide
  have p : pad (2^128) = 2637847805588670259406004708773396989 := by decide
  have l : logarithm (2^128) = 129 := by decide
  rw [h, p, l]
  norm_num
  omega

theorem test_large (qmin : 100000 ≤ c.q) (qmax : c.q ≤ 639999117340261071)
    (rank : m 200 = ((2^128 : ℕ) : ℤ)) (q : m 201 = (c.q : ℤ)) :
    Runs (window (2^128) c.q) branchText m (ticks (2^128)) writes (fun u =>
      u 30 = 1 ∧ Values c (2^128) u ∧ u 31 = 129 ∧ u 33 = 6646149144) := by
  apply (run_fixed qmin rank q).result
  intro u _ r
  have pass := (large_iff qmin).mpr qmax
  have v := r.accepted pass
  exact ⟨r.one_iff.mpr pass, v, v.log, v.level⟩

/-- Exact equality in the cold bound at the minimum permitted divisor. -/
theorem cold_edge (h : ℕ) :
    let a := 9559130120000000000000000
    let d : Schedule := ⟨h,100000⟩
    cold d a = 8*(height a + 1) ∧ Regime.main d (a-1) = false ∧ Regime.main d a = true := by
  change cold ⟨0,100000⟩ 9559130120000000000000000 = _ ∧
    Regime.main ⟨0,100000⟩ (9559130120000000000000000 - 1) = false ∧
    Regime.main ⟨0,100000⟩ 9559130120000000000000000 = true
  decide

#print axioms test_zero
#print axioms test_four
#print axioms test_five
#print axioms test_large
#print axioms cutoff_edge
#print axioms cold_edge

end CVPRelease.Branch
