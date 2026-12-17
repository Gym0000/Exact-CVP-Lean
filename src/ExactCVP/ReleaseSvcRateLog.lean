import ExactCVP.ReleaseSvcRateBounds

/-!
# A pointwise log-cost estimate

The copy term uses the width of the relocated gate and no guest clock.
The simulation and journal terms also use the width of the slot count.
Setup and the deterministic suffix retain their original exact formulas.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinftySVP.Algorithm (addressBits)

/-- A numerical bound valid before taking any rates. The first width covers
all relocated jump targets in the installer, guest, exporter and cleanup.
The second also pays for the journal index. -/
theorem price_log_bound (F p pc size l t : ℕ) :
    let w := 1 + addressBits F + addressBits (Tags.gatePC pc size)
    let u := w + addressBits (l + 1 + (t + 1))
    Decode.price F p pc size l t ≤
      VectorCall.setupPrice p l + Decode.overhead F (ShortBits.cap l) +
      512 * ((1 + ShortBits.cap l) * w) +
      1024 * ((l + 1) * u) + 1048576 * ((t + 1) * u) := by
  let gate := Tags.gatePC pc size
  let base := Simulation.boundary (pc + 17) size
  let slots := l + 1 + (t + 1)
  let c := ShortBits.cap l
  intro w u
  have end_le : base + 20 ≤ gate := by
    unfold base Simulation.boundary Simulation.stride gate Tags.gatePC
    omega
  have init_le : pc + 2 ≤ gate := by unfold gate Tags.gatePC; omega
  have atInit : addressBits (pc + 2) ≤ addressBits gate := Nat.size_le_size init_le
  have atCopy : addressBits base ≤ addressBits gate :=
    Nat.size_le_size ((Nat.le_add_right ..).trans end_le)
  have atErase : addressBits (base + 20) ≤ addressBits gate := Nat.size_le_size end_le
  have idx : addressBits l ≤ addressBits slots := Nat.size_le_size (by unfold slots; omega)
  have wide : u = 1 + addressBits F + addressBits gate + addressBits slots := rfl
  have host : w = 1 + addressBits F + addressBits gate := rfl
  have install := Nat.mul_le_mul_left (l + 1)
    (show 1 + addressBits F + addressBits (pc + 2) ≤ u by omega)
  have journal := (LinkRate.logBits_range_le F l).trans (Nat.mul_le_mul_left _
    (show addressBits F + addressBits l + 2 ≤ 2 * u by omega))
  rw [Nat.mul_left_comm] at journal
  have simulation := Nat.mul_le_mul_left (t + 1) (Nat.mul_le_mul_left 4096
    (show 1 + addressBits F + addressBits base + addressBits slots ≤ u by omega))
  rw [Nat.mul_left_comm (t + 1) 4096 u] at simulation
  have copy := Nat.mul_le_mul (Nat.add_le_add_left (min_le_left c slots) 1)
    (show 1 + addressBits F + addressBits base ≤ w by omega)
  have clear := Nat.mul_le_mul (show slots + 1 ≤ (l + 1) + 2 * (t + 1) by unfold slots; omega)
    (show 1 + addressBits F + addressBits slots + addressBits (base + 20) ≤ u by omega)
  rw [Nat.add_mul (l + 1), Nat.mul_assoc 2] at clear
  have space := Nat.le_mul_of_pos_right (t + 1) (show 0 < u by omega)
  dsimp only [w, u, c, slots, base, gate] at install journal simulation copy clear space ⊢
  simp only [Decode.price, Tags.price, Tags.allowance, VectorCall.price, Export.linkedBudget,
    Invoke.allowance, Simulation.price, Export.overhead, List.length_range,
    Nat.mul_assoc 308]
  omega

/-- The true price already includes the guest bound, even if length is zero. -/
theorem guest_le_price (F p pc size l t : ℕ) : t ≤ Decode.price F p pc size l t := by
  unfold Decode.price Tags.price Tags.allowance
  omega

/-- With these length and width bounds, the set of nonnegative upper rates
of the actual price is exactly that of the selected guest budget. -/
theorem price_rate_iff {F p pc l T : Cost} {ρ : ℝ} (hr : 0 ≤ ρ)
    (hF : SmallBits F) (hp : SmallBits p) (hb : SmallBits pc)
    (hl : HasRate l 0) (size : ℕ) :
    HasRate (fun n L => Decode.price (F n L) (p n L) (pc n L) size (l n L) (T n L)) ρ ↔
      HasRate T ρ :=
  ⟨fun h => h.mono fun _ _ => guest_le_price ..,
    fun ht => price_rate_of_bits hr hF hp hb hl ht size⟩

#print axioms price_log_bound
#print axioms price_rate_iff

end CVPRelease.SvcRate
