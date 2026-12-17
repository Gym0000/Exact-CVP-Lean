import ExactCVP.ReleasePickLoopHost

/-! # Exact clock counts after both cuts have reached the end -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem tie_fuel : fuel jumpData 1 2 = 656 := by decide

private theorem full_scan {t : ℚ} {q : Fraction} {b : ℕ}
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s) (ht : Represents q t)
    (st : s ≤ t) (all : (Pick.scan xs b s).val = m) : (Pick.scan xs b t).val = m := by
  obtain ⟨_, pass, _⟩ := scan_spec hx hs b
  obtain ⟨bound, _, fail⟩ := scan_spec hx ht b
  refine le_antisymm bound (le_of_not_gt fun lt => ?_)
  let r : Fin m := ⟨(Pick.scan xs b t).val, lt⟩
  have h := (cross_iff (hx r) hs).mp (pass r (by rw [all]; exact r.isLt))
  have good := (cross_iff (hx r) ht (b := b)).mpr
    (h.trans (mul_le_mul_of_nonneg_left st (sq_nonneg _)))
  exact (not_lt.mpr good) (fail lt)

/-- Increasing the candidate index after a full pair leaves both cuts full. -/
theorem saturated (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (lo : (Pick.lowerCut xs s n i).val = m) (hi : (Pick.upperCut xs s n i).val = m)
    (ij : i ≤ j) :
    (Pick.lowerCut xs s n j).val = m ∧ (Pick.upperCut xs s n j).val = m := by
  have mono {x y d : ℕ} (le : x ≤ y) (pos : 0 < d) :
      Pick.rescale s x d ≤ Pick.rescale s y d := by
    rw [Pick.rescale_eq hs.nonneg _ _ pos, Pick.rescale_eq hs.nonneg _ _ pos]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) hs.nonneg) (Nat.cast_nonneg _)
  have pow : power n i ≤ power n j :=
    Nat.pow_le_pow_right (Pick.N_pos n) (Nat.mul_le_mul_left 24 ij)
  have den : 0 < Nat.pow (Pick.N n) 8 := pow_pos (Pick.N_pos _) _
  exact ⟨full_scan hx (hs.lower n i) (hs.lower n j) (mono pow den) lo,
    full_scan hx (hs.upper n i) (hs.upper n j)
      (mono (Nat.mul_le_mul_right _ pow) (by decide)) hi⟩

/-- The program continues scanning after a zero gap. Once both cuts
are full, every later comparison is a tie and every visit costs the same. -/
theorem elapsed_saturated (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (pos : 1 ≤ i) (lo : (Pick.lowerCut xs s n i).val = m)
    (hi : (Pick.upperCut xs s n i).val = m) (t : ℕ) :
    elapsed xs s n (i+t) = elapsed xs s n i + t*(44+34*m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have zero : bestGap xs s n (i+t) = 0 := by
      rw [bestGap, ite_eq_right (by omega : i+t ≠ 0), winner]
      have h := (Pick.search_spec (Pick.gap xs s n) (show 0 < i+t by omega)).2.2
        i pos (by omega)
      have gap : Pick.gap xs s n i = 0 := by rw [Pick.gap, lo, hi, Nat.sub_self]
      exact Nat.eq_zero_of_le_zero (h.trans_eq gap)
    obtain ⟨left, right⟩ := saturated hx hs lo hi (j := i+t+1) (by omega)
    have one : visitSteps xs s n (i+t) + 3 = 44+34*m := by
      simp only [visitSteps, callSteps, pairSteps, scanSteps, gapSteps, selectSteps, zero,
        left, right, lt_self_iff_false, Nat.not_lt_zero, ite_false]
      omega
    rw [Nat.add_succ, elapsed, ih, Nat.succ_mul t (44+34*m)]
    omega

/-- Evaluate only the first two visits numerically. The remaining 25
visits follow from the stabilization lemma, even for very large powers. -/
theorem unsorted_fuel : fuel values varianceValue 3 = 4867 := by
  obtain ⟨_, _, cnt, _, _, _, lo, hi, _⟩ := unsorted_cuts
  have first : elapsed values varianceValue 3 2 = 326 := by decide
  have rest := elapsed_saturated sample_exact variance_exact (by decide) lo hi 25
  rw [fuel, cnt, show 27 = 2+25 from rfl, rest, first]
  decide

theorem seven_exact (dirty : Memory) (after : Program) :
    let P := host (List.replicate 7 .halt) after
    ∃ entry z : State, entry.pc = 7 ∧ entry.halted = false ∧
      Source sample (strided 300 5 4) variance 3 entry.mem ∧
      (∀ r ∈ writes, entry.mem r = dirty r) ∧
      run P 4867 entry = PMF.pure z ∧ z.pc = 117 ∧ z.halted = false ∧
      WordsAt z.mem 50 [2,4,4,0,↑(8^48 : ℕ)] ∧
      Metered P entry z 4867 (addrBits (strided 300 5 4) 4 117)
        (wordBound (fieldBits sample variance) (ScalarBounds.bits 3)
          (addrBits (strided 300 5 4) 4 117)) := by
  intro P
  obtain ⟨entry, z, pc, live, src, keep, path, done, awake, words, placedRun⟩ :=
    at_seven dirty after
  rw [← unsorted_fuel]
  exact ⟨entry, z, pc, live, src, keep, path, done, awake, words, placedRun.prices⟩

#print axioms tie_fuel
#print axioms elapsed_saturated
#print axioms unsorted_fuel
#print axioms seven_exact

end CVPRelease.PickLoop
