import ExactCVP.ReleaseCyclePriceControl

/-!
# An explicit polynomial for the entire cycle

The coefficient sees the original side, bank and entry PC only through
their binary widths. The full vote coefficient is evaluated at a width
large enough for the relocated vote. All other costs are bounded directly
by polynomials, so a single common power of the original side suffices.
-/

namespace CVPRelease.CyclePrice

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum
open TilePrice (heightBound)
open VerifyBlock (bitCount bitCount_eq)

/-- Arguments after the solver constant are edge width, original side
width, bank width, entry PC width and guest program length. -/
def coefficient (K w s f c n : ℕ) : ℕ :=
  let H := heightBound w s
  let B := w+3+s
  initFactor H B f c +
    (28*H * (controlFactor H B c n + VoteRate.paddedCoefficient K w s f (c+9) n) +
      terminalFactor H B f c n)

/-- The complete polynomial, with the vote cubic expanded. The first
term pays for initialization. Each visit pays for control and a vote,
and the last summand pays for the final dispatch and physical leaf. -/
theorem coefficient_eq (K w s f c n : ℕ) :
    let H := w+3*s+1
    let B := w+3+s
    let D := 2*(w+4)
    let j := c+n+10
    let a := f+2*B+j
    let u := 1+H+f+(c+9)+n+(K+3*B)+B
    let q := 11503948*u^3 + 21604500*u^2 + 96889932*u + 15388608
    let vote := q * D^2 + 16*(u+12)*(17188*u+79825) * (K*D^3)
    coefficient K w s f c n =
      40000 * (f+c+9)^3 * (H+B+f+1)^3 +
        (28*H * ((11+j + (57*(28+(H+10*B+17)^2) + (9+(c+8)+B))) + vote) +
          (11+j + (1+3*a+(H+a+6)^2)*38)) := by
  intro H B D j a u
  rw [← VoteRate.coefficient_eq u]
  rfl

/-- Executable specialization to raw dimensions and addresses. This
integer needs neither the solver time function nor a real exponent. -/
def factor (K w N F pc n : ℕ) : ℕ :=
  coefficient K w (bitCount N) (bitCount F) (bitCount pc) n

theorem factor_eq (K w N F pc n : ℕ) :
    factor K w N F pc n =
      coefficient K w N.size (addressBits F) (addressBits pc) n := by
  rw [factor, bitCount_eq, bitCount_eq, bitCount_eq]
  rfl

/-- Only the width supplied to the polynomial is increased. -/
theorem vote_mono (K w s f n : ℕ) {c d : ℕ} (le : c ≤ d) :
    VoteRate.paddedCoefficient K w s f c n ≤ VoteRate.paddedCoefficient K w s f d n := by
  simp only [VoteRate.paddedCoefficient_eq, VoteRate.coefficient_eq]
  gcongr

private theorem sum_le {a b A B : ℕ} {r : ℝ}
    (ha : (a : ℝ) ≤ A*r) (hb : (b : ℝ) ≤ B*r) :
    (↑(a+b : ℕ) : ℝ) ≤ (↑(A+B : ℕ) : ℝ)*r := by
  rw [Nat.cast_add, Nat.cast_add, add_mul]
  exact add_le_add ha hb

private theorem visits_le {h H a A : ℕ} {r : ℝ} (hh : h ≤ H) (ha : (a : ℝ) ≤ A*r) :
    (↑(28*h*a : ℕ) : ℝ) ≤ (↑(28*H*A : ℕ) : ℝ)*r := by
  rw [Nat.cast_mul, Nat.cast_mul (28*H), mul_assoc]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 28 hh))
    (Nat.cast_nonneg a)).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))

/-- Combine one resource at a time. No lower bound on the number of
visits, or on the cost of any individual visit, is required. -/
private theorem total_le {h H i x y g I X Y G V : ℕ} {r : ℝ}
    (one : 1 ≤ r) (hh : h ≤ H) (hi : i ≤ I) (hx : x ≤ X) (hy : y ≤ Y)
    (hg : (g : ℝ) ≤ G*r) (hv : G ≤ V) :
    (↑(i + (28*h*(x+g) + y) : ℕ) : ℝ) ≤ (↑(I + (28*H*(X+V) + Y) : ℕ) : ℝ)*r := by
  have lift {a b : ℕ} (le : a ≤ b) : (a : ℝ) ≤ b*r :=
    (Nat.cast_le.mpr le).trans (le_mul_of_one_le_right (Nat.cast_nonneg b) one)
  have vote := hg.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (zero_le_one.trans one))
  exact sum_le (lift hi) (sum_le (visits_le hh (sum_le (lift hx) vote)) (lift hy))

variable {N w h K base dst p F : ℕ} {T : ℕ → ℕ} {δ θ : ℝ}

/-- The arithmetic bound needs just two pointer inequalities. The real
power uses the original side even if the height dominates the padding. -/
theorem padded_rate_of_bounds (Z : Program) (pc : ℕ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hh : h ≤ heightBound w N.size)
    (hb : base ≤ F) (room : p + VoteEnter.capacity (padSize N h) ≤ F) :
    let cost := Cycle.cap Z pc N h base p F T
    let C := coefficient K w N.size (addressBits F) (addressBits pc) Z.length
    (cost.time : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (cost.ticks : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  have one : (1 : ℝ) ≤ (N : ℝ) ^ (3 - θ) := by
    have := (le_min_iff.mp hle).2
    exact Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  have side := TilePrice.padSize_size_le hN hh
  have init := init_le pc (show p ≤ F by omega) hh side
  have step := control_le pc Z.length (padSize_spec N h).2.1 hh side
  have tail := terminal_le pc Z.length hb hh side
  have vote := VoteRate.padded_rate Z (Cycle.votePC (pc+82)) rate hθ hle hN hh room
  have larger := vote_mono K w N.size (addressBits F) Z.length (vote_bits pc)
  rw [cap_eq]
  exact ⟨total_le one hh init.1 step.1 tail.1 vote.1 larger,
    total_le one hh init.2 step.2 tail.2 vote.2 larger⟩

/-- Both counters of the actual closed cap, under the same buffer layout
used to execute the placed code. The solver need not be monotone. -/
theorem padded_rate (Z : Program) (pc : ℕ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hh : h ≤ heightBound w N.size)
    (room : VoteEnter.Layout N (padSize N h) base dst p F) :
    let cost := Cycle.cap Z pc N h base p F T
    let C := coefficient K w N.size (addressBits F) (addressBits pc) Z.length
    (cost.time : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (cost.ticks : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  have := room.tables
  have := room.fields
  have := room.wire
  exact padded_rate_of_bounds Z pc rate hθ hle hN hh (by omega) room.wire

/-- Only the value of the guest time function at the selected padding
can affect either counter of this cap. -/
theorem cap_congr {U : ℕ → ℕ} (Z : Program) (pc base p F : ℕ)
    (eq : T (padSize N h) = U (padSize N h)) :
    Cycle.cap Z pc N h base p F T = Cycle.cap Z pc N h base p F U := by
  simp only [Cycle.cap, Cycle.budget, VoteEnter.guestCharge, eq]

/-- A local solver inequality at the selected side suffices. Extend by
zero elsewhere to apply the uniform vote theorem without comparing
different padded sides. -/
theorem padded_rate_at (Z : Program) (pc : ℕ)
    (rate : (T (padSize N h) : ℝ) ≤ K * (padSize N h : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hh : h ≤ heightBound w N.size)
    (room : VoteEnter.Layout N (padSize N h) base dst p F) :
    let cost := Cycle.cap Z pc N h base p F T
    let C := coefficient K w N.size (addressBits F) (addressBits pc) Z.length
    (cost.time : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (cost.ticks : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  let U := fun P => if P = padSize N h then T P else 0
  have extRate (P : ℕ) (_ : 2 ≤ P) : (U P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ) := by
    unfold U
    split
    · subst P
      exact rate
    · rw [Nat.cast_zero]
      positivity
  have same : T (padSize N h) = U (padSize N h) := (ite_eq_left rfl).symm
  rw [cap_congr Z pc base p F same]
  exact padded_rate Z pc extRate hθ hle hN hh room

#print axioms coefficient
#print axioms factor
#print axioms coefficient_eq
#print axioms factor_eq
#print axioms vote_mono
#print axioms sum_le
#print axioms visits_le
#print axioms total_le
#print axioms padded_rate_of_bounds
#print axioms padded_rate
#print axioms cap_congr
#print axioms padded_rate_at

end CVPRelease.CyclePrice
