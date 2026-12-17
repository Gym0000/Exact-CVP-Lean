import ExactCVP.ReleaseBranchText

/-! # Rank arithmetic and the bit budget for the two thresholds -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

open ScalarBounds (size_mul size_add)

variable {c : Schedule} {n : ℕ}

theorem log_size (n : ℕ) : logarithm n = (2*n-1).size :=
  ScalarBounds.bits_eq_size _

theorem log_pos (hn : 0 < n) : 0 < logarithm n := by
  rw [log_size, Nat.size_pos]
  omega

theorem log_le (n : ℕ) : logarithm n ≤ n.size + 1 := by
  rw [log_size]
  exact (Nat.size_le_size (show 2*n-1 ≤ n+n by omega)).trans (size_add le_rfl le_rfl)

theorem log_bits (n : ℕ) : (logarithm n).size ≤ n.size + 1 :=
  (Setup.size_self _).trans (log_le n)

theorem pad_le (n : ℕ) : pad n ≤ n := by
  unfold pad
  split
  · exact Nat.zero_le _
  · have := Nat.div_le_self (n-1) (logarithm n)
    omega

theorem hot_le (c : Schedule) (n : ℕ) : hot c n ≤ n := Nat.div_le_self _ _

theorem labels_le (c : Schedule) (n : ℕ) : labels c n ≤ n :=
  (Nat.div_le_self _ _).trans (hot_le c n)

theorem cold_le (c : Schedule) (n : ℕ) : cold c n ≤ n :=
  (Nat.div_le_self _ _).trans (labels_le c n)

theorem height_eq (n : ℕ) :
    height n = 24 * ((logarithm n * logarithm n) * (logarithm n * logarithm n)) := by
  change 24 * (logarithm n)^4 = _
  ring

theorem height_bits (n : ℕ) : (height n).size ≤ 4*n.size + 9 := by
  rw [height_eq]
  have sq := size_mul (log_bits n) (log_bits n)
  exact (size_mul (by decide : (24 : ℕ).size ≤ 5) (size_mul sq sq)).trans (by omega)

theorem cold_limit_bits (n : ℕ) : (8 * (height n + 1)).size ≤ 4*n.size + 14 := by
  have h1 : (1 : ℕ).size ≤ 4*n.size + 9 :=
    (show (1 : ℕ).size ≤ 1 by decide).trans (by omega)
  exact (size_mul (by decide : (8 : ℕ).size ≤ 4)
    (size_add (height_bits n) h1)).trans (by omega)

/-- Bound the actual product before the final addition. -/
theorem product_bits (n : ℕ) :
    ((2 * height n + 1) * height n).size ≤ 8*n.size + 20 := by
  have hj := height_bits n
  have h1 : (1 : ℕ).size ≤ 4*n.size + 9 + 1 :=
    (show (1 : ℕ).size ≤ 1 by decide).trans (by omega)
  rw [two_mul]
  exact (size_mul (size_add (size_add hj hj) h1) hj).trans (by omega)

theorem cutoff_bits (n : ℕ) :
    ((2 * height n + 1) * height n + 4).size ≤ 8*n.size + 21 := by
  exact size_add (product_bits n) ((show (4 : ℕ).size ≤ 3 by decide).trans (by omega))

theorem main_iff (c : Schedule) (n : ℕ) :
    Regime.main c n = true ↔
      4 ≤ n ∧ 28 ≤ logarithm n ∧ 8 ≤ pad n ∧ 8*(height n + 1) ≤ cold c n ∧
        (2*height n+1)*height n+4 ≤ pad n := by
  simp only [Regime.main, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem Result.accepted {m : Memory} (h : Result c n m) (pass : Regime.main c n = true) :
    Values c n m :=
  h.positive (lt_of_lt_of_le (by decide : 0 < 4) ((main_iff c n).mp pass).1)

theorem Result.one_iff {m : Memory} (h : Result c n m) :
    m 30 = 1 ↔ Regime.main c n = true := by
  rw [h.flag]
  cases Regime.main c n <;> decide

theorem Result.zero_iff {m : Memory} (h : Result c n m) :
    m 30 = 0 ↔ Regime.main c n = false := by
  rw [h.flag]
  cases Regime.main c n <;> decide

theorem preserved {m u : Memory} (h : SameOutside writes m u) {i : ℕ}
    (lo : 200 ≤ i) (hi : i ≤ 255) : u i = m i := by
  apply h
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem check_subset : checkWrites ⊆ writes := by
  intro i hi
  simp only [checkWrites, writes, Finset.mem_union, mem_rg, Finset.mem_insert,
    Finset.mem_singleton] at *
  omega

theorem counter_subset : Setup.loopWrites ⊆ writes := by
  intro i hi
  simp only [Setup.loopWrites, writes, Finset.mem_union, mem_rg, Finset.mem_insert,
    Finset.mem_singleton] at *
  omega

end CVPRelease.Branch
