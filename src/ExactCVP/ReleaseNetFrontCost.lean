import ExactCVP.ReleaseNetFrontSpace

/-! # Explicit polynomial bounds for the standalone window

The sizes of the physical tape base and the entry PC remain visible because
the machine charges for addresses and for absolute jump targets. No cost
parameter depends on a guessed bin, the modulus or the old scratch values.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming Program → RAMProgram, State → RAMState, Instr → RAMInstr,
  run → ramRun, step → ramStep, space → ramSpace, bits → ramBits, addressBits → addrBits,
  instructionCost → ramCost, deterministicState → nextState
open LinftySVP.Algorithm.Structured renaming fragment → ramFragment
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {p n H : ℕ} {x : Tape n H}
  {P : RAMProgram} {s z y : RAMState}

private theorem sum_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have ha := Nat.size_le.mp (le_max_left a.size b.size)
  have hb := Nat.size_le.mp (le_max_right a.size b.size)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem prod_size (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.lt_size_self _).le
    (Nat.lt_size_self _) (Nat.two_pow_pos _)

private theorem max_size (a b : ℕ) : (max a b).size = max a.size b.size := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.size_le_size h)]
  · rw [max_eq_left h, max_eq_left (Nat.size_le_size h)]

theorem length_le (n H : ℕ) :
    NetTape.length n H ≤ 4*H + 17 + n*(H+17) := by
  rw [NetTape.length_eq]
  have := bin_le H
  unfold NetTape.binBits at this
  omega

theorem length_size (n H : ℕ) : (NetTape.length n H).size ≤ n.size + H.size + 9 := by
  apply (Nat.size_le_size (length_le n H)).trans
  have h₁ := prod_size 4 H
  have h₂ := sum_size (4*H) 17
  have h₃ := sum_size H 17
  have h₄ := prod_size n (H+17)
  have h₅ := sum_size (4*H+17) (n*(H+17))
  have : (4 : ℕ).size = 3 := by decide
  have : (17 : ℕ).size = 5 := by decide
  omega

theorem address_size (p n H : ℕ) :
    addrBits (window p n H).hi ≤ p.size + n.size + H.size + 10 := by
  change (max 258 (p + NetTape.length n H)).size ≤ _
  rw [max_size]
  have := sum_size p (NetTape.length n H)
  have := length_size n H
  have : (258 : ℕ).size = 9 := by decide
  omega

theorem price_size (p n H pc : ℕ) :
    addrBits (max (window p n H).hi (pc+136)) ≤ p.size + pc.size + n.size + H.size + 10 := by
  change (max (window p n H).hi (pc+136)).size ≤ _
  rw [max_size]
  have ha : (window p n H).hi.size ≤ p.size + n.size + H.size + 10 := address_size ..
  have := sum_size pc 136
  have : (136 : ℕ).size = 8 := by decide
  omega

theorem data_size (p n H : ℕ) :
    dataWidth (window p n H) ≤ p.size + n.size + H.size + H + 29 := by
  change H+17 + addrBits (window p n H).hi + 2 ≤ _
  have := address_size p n H
  omega

/-- An explicit polynomial in the actual rank and height and the address widths. -/
def timePoly (n H baseBits pcBits : ℕ) :=
  let b := baseBits + pcBits + n + H + 10
  (1 + 3*b + Nat.pow (H+b+20) 2) * (55*H+324)

/-- Additional sparse bits, including all direct addresses and all sign bits. -/
def spacePoly (n H baseBits : ℕ) :=
  20 * (2*(baseBits + n + 2*H + 29) + 11)

theorem time_bound (p n H pc : ℕ) :
    (window p n H).unit (pc+136) * budget H ≤ timePoly n H p.size pc.size := by
  let b := addrBits (max (window p n H).hi (pc+136))
  let c := p.size + pc.size + n + H + 10
  have bc : b ≤ c := by
    have := price_size p n H pc
    have := Setup.size_self n
    have := Setup.size_self H
    unfold b c
    omega
  change (1+3*b+(H+17+b+3)^2) * budget H ≤ (1+3*c+(H+c+20)^2) * (55*H+324)
  exact Nat.mul_le_mul (Nat.add_le_add (by omega)
    (Nat.pow_le_pow_left (by omega) 2)) (budget_le H)

theorem space_bound (p n H : ℕ) : overhead (window p n H) ≤ spacePoly n H p.size := by
  have := data_size p n H
  have := Setup.size_self n
  have := Setup.size_self H
  unfold overhead spacePoly
  omega

/-- All prefix states satisfy the polynomial cost and frame contracts. -/
theorem Execution.polynomial (g : Execution (window p n H) P s z p x)
    {j : ℕ} (hj : j ≤ ticks x) (hy : y ∈ (ramRun P j s).support) :
    Entry y.mem p x ∧ SameOutside writes s.mem y.mem ∧
    y.time ≤ s.time + timePoly n H p.size s.pc.size ∧
    ramSpace y.mem ≤ ramSpace s.mem + spacePoly n H p.size ∧
    y.peak ≤ max s.peak (ramSpace s.mem + spacePoly n H p.size) := by
  obtain ⟨res, fr⟩ := g.resident hj hy
  obtain ⟨mem, peak, time⟩ := g.resources hj hy
  have step := Nat.add_le_add_left (space_bound p n H) (ramSpace s.mem)
  exact ⟨res, fr, time.trans (Nat.add_le_add_left (time_bound ..) _),
    mem.trans step, peak.trans (max_le_max le_rfl step)⟩

#print axioms timePoly
#print axioms spacePoly
#print axioms length_size
#print axioms time_bound
#print axioms space_bound
#print axioms Execution.polynomial
end CVPRelease.NetFront
