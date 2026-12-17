import ExactCVP.ReleaseAttemptText

/-!
# External word and instruction bounds

The unreduced numerator needs at most 5w + 2p + 6 magnitude bits.
The coin precision is at most 3p + 37. Their sum fits 5(w+p) + 43.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits exponentNum exponentDen nearest)
open GDD.Sampling

def candidate (q c : ℚ) (p i : ℕ) : ℤ := lo q c p + (i : ℤ)

def width (t : ℕ) := GaussRAM.width (5*t + 43)

theorem width_eq (t : ℕ) :
    width t = 4096 * (10*t+94)^2 + 10*(5*t+44) +
      (4096 * (10*t+94)^2 + 20*(5*t+44) + 2)^2 + 1 := by
  rw [width, GaussRAM.width_eq, show 2*(5*t+43)+8 = 10*t+94 by omega]

theorem small_le (t : ℕ) : 5*t + 43 ≤ width t :=
  le_trans (by omega : 5*t + 43 ≤ 10*(5*t+43+1))
    ((GaussRAM.small_le _).trans (GaussRAM.argWidth_le _))

theorem width_mono_gauss {a b : ℕ} (le : a ≤ b) : GaussRAM.width a ≤ GaussRAM.width b := by
  have lin : 10*(a+1) ≤ 10*(b+1) := by omega
  have args : GaussRAM.argWidth a ≤ GaussRAM.argWidth b :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) lin
  exact Nat.add_le_add (Nat.add_le_add args
    (Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add args lin) le_rfl) 2)) le_rfl

def window (t : ℕ) : Window := ExpLoop.window (width t)

theorem window_room (t : ℕ) : ctl < (window t).hi := ExpLoop.window_room _
theorem window_width (t : ℕ) : width t ≤ ((window t).env 0).width := ExpLoop.window_width _

variable {q c : ℚ} {w p i u : ℕ}

theorem precision_le (hp : 1 ≤ p) : h p ≤ 3*p+37 := by
  have bound := ScalarBounds.scalarBudgetCoinBits_le hp
  rw [ScalarBounds.scalarBudgetCoinBits_eq] at bound
  exact bound

theorem gauss_le (w : ℕ) (hp : 1 ≤ p) :
    GaussRAM.width (5*w+2*p+6 + h p) ≤ width (w+p) :=
  width_mono_gauss (by have := precision_le hp; omega)

theorem budget_le (hp : 1 ≤ p) : 1 + (1 + (13 + (GaussRAM.ticks (h p) + 5))) ≤ ticks p := by
  unfold GaussRAM.ticks ticks
  have := precision_le hp
  omega

theorem count_budget (hq : 0 < q) (c : ℚ) (p : ℕ) :
    count q c p = scalarWindowCount (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p)) := by
  rw [SamplingABI.count_eq hq, ScalarBounds.scalarBudgetT_eq]

theorem lo_budget (hq : 0 < q) (c : ℚ) (p : ℕ) :
    lo q c p = scalarWindowLo (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p)) := by
  rw [SamplingABI.lo_eq hq, ScalarBounds.scalarBudgetT_eq]

theorem candidate_bounds (hq : 0 < q) (s : ScalarBounds.ShiftedBounds q c w p)
    (valid : i < count q c p) : ScalarBounds.CandidateBounds q c w p (candidate q c p i) := by
  rw [count_budget hq] at valid
  unfold candidate
  rw [lo_budget hq]
  exact s.candidate _ (scalarWindowValue_mem valid)

/-- Bounds used before the index branch. No candidate hypothesis is needed. -/
structure GateBits (q c : ℚ) (p i d : ℕ) : Prop where
  cells : addressBits (count q c p) ≤ d
  index : addressBits i ≤ d
  guard : bits ((count q c p : ℤ) - i) ≤ d
  lower : bits (lo q c p) ≤ d

theorem gate_bits (hq : 0 < q) (s : ScalarBounds.ShiftedBounds q c w p)
    (hi : i < 2 ^ indexSize q c p) {d : ℕ} (wide : width (w+p) ≤ d) :
    GateBits q c p i d := by
  have small := (small_le _).trans wide
  have cells : addressBits (count q c p) ≤ (w+1)/2+p+5 := by
    rw [count_budget hq]
    exact s.countSize
  have index : addressBits i ≤ (w+1)/2+p+5 := by
    have bound : indexSize q c p ≤ (w+1)/2+p+5 := by
      rw [indexSize, count_budget hq]
      exact s.index
    exact (Nat.size_le.mpr hi).trans bound
  have lower := s.lo
  rw [← lo_budget hq, ScalarBounds.signedBits_eq] at lower
  exact ⟨cells.trans (by omega), index.trans (by omega),
    (bits_sub_bound (count q c p : ℤ) i cells index).trans (by omega),
    (show (lo q c p).natAbs.size ≤ d by omega)⟩

theorem coin_bits (hu : u < 2 ^ h p) : addressBits u ≤ h p :=
  Nat.size_le.mpr hu

theorem comparison_bits {ticket : ℕ} (ht : ticket ≤ 2 ^ h p) (hu : u < 2 ^ h p) :
    bits ((ticket : ℤ) - u) ≤ h p+2 := by
  have bound : addressBits ticket ≤ h p+1 :=
    (Nat.size_le_size ht).trans_eq Nat.size_pow
  exact bits_sub_bound _ _ bound ((coin_bits hu).trans (Nat.le_succ _))

end CVPRelease.Attempt
