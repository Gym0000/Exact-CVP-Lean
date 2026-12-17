import ExactCVP.ReleaseInstallLoop

/-!
# Cost of the copy

All sums use the widths of the operands read by the corresponding RAM
instructions. No term depends on the previous contents of scratch cells.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest


variable {F p i pc : ℕ} {x : List Bool} {m : Memory}

theorem ticks_bound (n : ℕ) : ticks (n+1) ≤ 15*(n+1) := by unfold ticks; omega

/-- Placing the loop just beyond the three initialization instructions costs
at most two extra bits in the literal of the back edge, even at PC zero. -/
theorem target_width (pc : ℕ) : addressBits (pc+3) ≤ addressBits pc + 2 := by
  apply Nat.size_le.mpr
  have : pc < 2^addressBits pc := Nat.lt_size_self pc
  rw [pow_add]
  omega

theorem round_bound (h : Layout F p x m) (hi : i ≤ x.length) (pc : ℕ) :
    roundCharge F p (pc+3) x i ≤ 270 + 25*addressBits F + addressBits pc := by
  have hn := h.fits
  have le (a : ℕ) (ha : a ≤ F) : addressBits a ≤ addressBits F := Nat.size_le_size ha
  have bi := le i (by omega)
  have bp := le p (by omega)
  have bs := le (p+i) (by omega)
  have bn := le x.length (by omega)
  have bl := le (x.length-i) (by omega)
  have bd := Log.double_bits_le i
  have bv := payload_bits h hi
  have bt := target_width pc
  have hw := Log.charge_le F i i (loadBits x i)
  unfold Log.budget at hw
  unfold roundCharge prepCharge
  omega

theorem charge_bound (h : Layout F p x m) (hi : i ≤ x.length+1) (pc : ℕ) :
    charge F p pc x i ≤ 36 + 2*addressBits F +
      i * (270 + 25*addressBits F + addressBits pc) := by
  induction i with
  | zero =>
    have hn := h.fits
    have bp : addressBits p ≤ addressBits F := Nat.size_le_size (by omega : p ≤ F)
    have bx : addressBits x.length ≤ addressBits F :=
      Nat.size_le_size (by omega : x.length ≤ F)
    simp only [charge, Finset.range_zero, Finset.sum_empty, Nat.zero_mul]
    omega
  | succ i ih =>
    rw [charge_succ, Nat.succ_mul i, ← Nat.add_assoc (36 + 2*addressBits F)]
    exact Nat.add_le_add (ih (by omega)) (round_bound h (by omega) pc)

/-- The entire cleanup potential of a consecutive journal. -/
theorem logBits_range (hi : i ≤ F) :
    logBits F (List.range i) ≤ 2*i*(1 + addressBits F) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have prev := ih (by omega)
    have bi : addressBits i ≤ addressBits F := Nat.size_le_size (by omega : i ≤ F)
    have bd := Log.data_bits_le F i
    rw [List.range_succ, CVPRelease.Heap.logBits_snoc, Nat.mul_succ, Nat.add_mul]
    omega

/-- The price covers the actual elapsed time and a reserve for the journal. -/
def budget (F pc n : ℕ) : ℕ := 308*n*(1 + addressBits F + addressBits pc)

theorem total_bound (h : Layout F p x m) (pc : ℕ) :
    charge F p pc x (x.length+1) + logBits F (List.range (x.length+1)) ≤
      budget F pc (x.length+1) := by
  have hn := h.fits
  have ht := charge_bound h le_rfl pc
  have hl := logBits_range (F := F) (i := x.length+1) (by omega)
  apply (Nat.add_le_add ht hl).trans
  unfold budget
  rw [Nat.mul_comm 308, Nat.mul_assoc _ 308, Nat.mul_comm 2 (x.length+1), Nat.mul_assoc _ 2]
  have init : 36 + 2*addressBits F ≤ (x.length+1) * (36 + 2*addressBits F) :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine (Nat.add_le_add (Nat.add_le_add init (le_refl _)) (le_refl _)).trans ?_
  rw [← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

end CVPRelease.Install
