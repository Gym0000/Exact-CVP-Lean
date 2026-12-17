import ExactCVP.ReleaseWalkInitLocal

/-!
# Cost polynomial and its dependence on placement

The actual opcode price includes the word copied from 204 and the
absolute jump targets. We give a single bound with an explicit address
ceiling, a uniform specialization when F covers these addresses, and a
bound with a placement-dependent coefficient for every fixed PC.
-/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

open LinftySVP.Algorithm.LinkedBounds

variable {N h p tape F pc A : ℕ} {H : Program} {s : State}

/-- The parameter for the cubic bound, with a positive constant term. -/
def sizeParam (h P A : ℕ) := h + P.log2 + A.log2 + 1

theorem ticks_eq (N h : ℕ) :
    ticks N h = 7*h.size + 6*(padSize N h).log2 + 17*Walk.multiplierBits N h + 45 := by
  rw [ticks, prepareTicks, TapeRAM.multiplierTicks, TapeRAM.widthTicks, TapeRAM.number_ticks,
    padSize, Nat.log2_two_pow, TapeRAM.exponent]
  omega

theorem ticks_le (N h A : ℕ) : ticks N h ≤ 200 * sizeParam h (padSize N h) A := by
  rw [ticks_eq, multiplier_length, sizeParam]
  have := Setup.size_self h
  omega

theorem data_width (N h : ℕ) (hp : p ≤ A) :
    (window N h p F).width ≤ 10 * sizeParam h (padSize N h) A := by
  change max (Walk.multiplierBits N h) p.size ≤ _
  rw [multiplier_length, sizeParam]
  have := (Nat.size_le_size hp).trans (WalkState.side_bits A)
  omega

theorem address_width (N h : ℕ) (hf : F ≤ A) (hc : pc + 82 ≤ A) :
    addressBits (max F (pc+82)) ≤ sizeParam h (padSize N h) A := by
  have := (Nat.size_le_size (max_le hf hc)).trans (WalkState.side_bits A)
  exact this.trans (by unfold sizeParam; omega)

theorem width_le (N h : ℕ) (hf : F ≤ A) (hp : p ≤ A) (hc : pc + 82 ≤ A) :
    ((window N h p F).env (pc+82)).width ≤ 13 * sizeParam h (padSize N h) A := by
  have data := data_width (F := F) N h hp
  have addr := address_width N h hf hc
  change (window N h p F).width + addressBits (max F (pc+82)) + 2 ≤ _
  have : 1 ≤ sizeParam h (padSize N h) A := Nat.succ_pos _
  omega

private theorem unit_le {a b n : ℕ} (pos : 1 ≤ n) (ha : a ≤ n) (hb : b ≤ 13*n) :
    1 + 3*a + (b+1)^2 ≤ 200 * n^2 := by
  have sq := Nat.pow_le_pow_left (show b+1 ≤ 14*n by omega) 2
  have large : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right n pos
  nlinarith

theorem time_le (N h : ℕ) (hf : F ≤ A) (hp : p ≤ A) (hc : pc+82 ≤ A) :
    time N h p F pc ≤ 40000 * sizeParam h (padSize N h) A ^ 3 := by
  let n := sizeParam h (padSize N h) A
  have cost : (window N h p F).unit (pc+82) ≤ 200*n^2 :=
    unit_le (Nat.succ_pos _) (address_width N h hf hc) (width_le N h hf hp hc)
  exact (Nat.mul_le_mul cost (ticks_le N h A)).trans_eq (by unfold n; ring)

/-- With the wire header and the image end in the address envelope,
the coefficient is uniform over all placements and all program lengths. -/
theorem time_le_bank (N h : ℕ) (hp : p ≤ F) (hc : pc+82 ≤ F) :
    time N h p F pc ≤ 40000 * sizeParam h (padSize N h) F ^ 3 :=
  time_le N h le_rfl hp hc

/-- For arbitrary addresses, separate the address ceiling from the
search size. This specialization has no hypotheses. -/
theorem time_le_any (N h p F pc : ℕ) :
    time N h p F pc ≤ 40000 * sizeParam h (padSize N h) (max F (max p (pc+82))) ^ 3 :=
  time_le N h (le_max_left ..) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..))

/-- An arbitrarily relocated fixed program still has a cubic bound in
height, log side and log bank for every header below the bank. -/
theorem time_le_placed (N h pc : ℕ) (hp : p ≤ F) :
    time N h p F pc ≤
      (40000 * ((pc+82).log2+1)^3) * sizeParam h (padSize N h) F ^ 3 := by
  let A := max F (pc+82)
  have bound := time_le N h (show F ≤ A from le_max_left ..)
    (hp.trans (le_max_left ..)) (le_max_right ..)
  have side : A.log2 ≤ F.log2 + (pc+82).log2 := by
    unfold A
    rcases le_total F (pc+82) with a | a
    · rw [max_eq_right a]; omega
    · rw [max_eq_left a]; omega
  have fac : sizeParam h (padSize N h) A ≤
      ((pc+82).log2+1) * sizeParam h (padSize N h) F := by
    have pos : 1 ≤ sizeParam h (padSize N h) F := Nat.succ_pos _
    have inc := Nat.mul_le_mul_left (pc+82).log2 pos
    rw [Nat.add_mul, one_mul]
    unfold sizeParam at *
    omega
  refine bound.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fac 3)).trans_eq ?_)
  rw [mul_pow, Nat.mul_assoc]

/-- The charge and prefix bounds use the same parameter and the same
real-time and live-space counters, including malformed initial peaks. -/
theorem Resources.polynomial (res : Resources H s N h tape p F)
    (hf : F ≤ A) (hp : p ≤ A) (hc : s.pc+82 ≤ A) :
    let n := sizeParam h (padSize N h) A
    ticks N h ≤ 200*n ∧ time N h p F s.pc ≤ 40000*n^3 ∧
    PrefixBounds H s (ticks N h) F (13*n) ∧
    TapeRAM.PrefixSafe H s (ticks N h) (40000*n^3) (writes tape N h) := by
  intro n
  have price : time N h p F s.pc ≤ 40000*n^3 := time_le N h hf hp hc
  refine ⟨ticks_le N h A, price, res.bounds.mono le_rfl (width_le N h hf hp hc), ?_⟩
  intro j hj u hu
  obtain ⟨live, fr, time, peak, sparse⟩ := res.safe j hj u hu
  exact ⟨live, fr, time.trans (Nat.add_le_add_left price _),
    peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _),
    sparse.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _)⟩

#print axioms time_le_any
#print axioms time_le_placed
#print axioms Resources.polynomial

end CVPRelease.WalkInit
