import ExactCVP.ReleaseRootFeeRates

/-! # Original-rank multipliers for a single cold or shifted call -/

namespace CVPRelease.RootFee

open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels table alpha gamma)
open LinkRate (rank_rate length_rate mul_zero_rate const_rate)
open FinishRate (capLimit listFactor size_rate)
open InputBounds (W)
open SpineBudget (coefficients)

inductive Mode where
  | cold
  | hot

def depth (c : Schedule) (n : ℕ) : Mode → ℕ
  | .cold => cold c n
  | .hot => hot c n

def allowance (c : Schedule) (n : ℕ) : Mode → ℕ
  | .cold => n - labels c n
  | .hot => table n

noncomputable def exponent (c : Schedule) : Mode → ℝ
  | .cold => 1 - alpha c
  | .hot => 1 - gamma c

/-- All concatenated roots, before parity selection and the list cutoff. -/
def roots (n a d : ℕ) := ForestInput.count n 4 * Front.cap a d (Regime.pad n)

/-- Only the movement prefix at the requested depth is passed to the list. -/
def moves (L d : ℕ) := W L * Nat.pow 2 (132*d)

def volume (n L a d : ℕ) :=
  FinishRate.count (roots n a d) (moves L d) (capLimit n L)

private theorem regroup (r k z a b p : ℕ) : r*(a*p)*(k*b)*z = a*b*(r*k*z*p) := by ac_rfl

theorem volume_le (n L a d : ℕ) : volume n L a d ≤ FuelRate.mass n L a d := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul
    (FinishRate.succ_pow (show roots n a d ≤
      ForestInput.count n 4 * 2^(a+19*d+4*Regime.pad n) from le_rfl))
    (FinishRate.succ_pow (show moves L d ≤ W L * 2^(132*d) from le_rfl)))
      (le_refl (capLimit n L+1))).trans_eq ?_
  simp only [FuelRate.mass,listFactor,FinishRate.factor,Nat.pow_eq]
  rw [show a+151*d = a+19*d+132*d by omega,pow_add _ _ (132*d),pow_add _ _ (4*Regime.pad n)]
  exact regroup _ _ _ _ _ _

theorem counters (n L a d : ℕ) :
    roots n a d + 1 ≤ volume n L a d ∧ moves L d + 1 ≤ volume n L a d ∧
    capLimit n L + 1 ≤ volume n L a d := by
  unfold volume FinishRate.count
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩

/-- X bounds incoming physical widths, both posted fractions and signed
correction rows. Its arguments are the original rank and wire length. -/
def width (j : Mode) (c : Schedule) (X : Cost) (n L : ℕ) :=
  L + n + W L + coefficients n L + X n L +
    Moves.bits (volume n L (allowance c n j) (depth c n j))

def price (j : Mode) (c : Schedule) (X : Cost) (n L : ℕ) :=
  let a := allowance c n j
  let d := depth c n j
  let M := volume n L a d
  let w := width j c X n L
  match j with
  | .cold => coldFee M (roots n a d) w
  | .hot => hotFee M w

def growth (j : Mode) (c : Schedule) (n L : ℕ) :=
  extra L n (roots n (allowance c n j) (depth c n j)) (moves L (depth c n j))

def room (j : Mode) (c : Schedule) (n L : ℕ) := dictionaries n + growth j c n L

def pointer (j : Mode) (c : Schedule) (X : Cost) (n L : ℕ) :=
  endBits (X n L) (room j c n L)

/-- Signed output width independent of placement, counts and posted fractions. -/
def digits (X : Cost) (n L : ℕ) :=
  max (coefficients n L) (X n L) + Moves.bits (capLimit n L) + 1

variable {c : Schedule} {ρ δ : ℝ} {X : Cost}

theorem digits_rate (h : HasRate X 0) : HasRate (digits X) 0 := by
  unfold digits
  simp only [Moves.bits_eq]
  exact ((FinishRate.max_rate SpineBudget.coefficients_rate h).add
    (size_rate FinishRate.capLimit_rate)).add (const_rate 1)

theorem range (fit : Fits c ρ δ) (j : Mode) :
    0 ≤ exponent c j ∧ exponent c j < 1 := by
  cases j <;> simp only [exponent,alpha,CVP.Parameters.beta] <;> constructor <;>
    linarith only [fit.gamma_bounds.1,fit.gamma_bounds.2]

theorem volume_rate (fit : Fits c ρ δ) (j : Mode) :
    HasRate (fun n L => volume n L (allowance c n j) (depth c n j)) (exponent c j) := by
  have fac : HasRate (fun n _ => listFactor (allowance c n j) (depth c n j)) (exponent c j) := by
    cases j
    · exact (FuelRate.direct_factor_rate fit).raise (FuelRate.savings fit).2.1
    · exact (FuelRate.hot_factor_rate fit).raise (FuelRate.savings fit).2.2.1
  exact (mul_zero_rate fac FinishRate.factor_rate).mono (fun n L => volume_le n L _ _)

/-- Time and the part of the allocation outside the dictionary intervals
have the schedule saving. The full cursor increment has exponent one. -/
structure Rates (j : Mode) (c : Schedule) (X : Cost) : Prop where
  widths : HasRate (width j c X) 0
  signed : HasRate (digits X) 0
  time : HasRate (price j c X) (exponent c j)
  additional : HasRate (growth j c) (exponent c j)
  allocation : HasRate (room j c) 1
  address : HasRate (pointer j c X) 0

theorem rates (fit : Fits c ρ δ) (x : HasRate X 0) (j : Mode) : Rates j c X := by
  have pos := (range fit j).1
  have vol := volume_rate fit j
  have hr : HasRate (fun n _ => roots n (allowance c n j) (depth c n j)) (exponent c j) :=
    vol.mono fun n L => Nat.le_of_succ_le (counters n L _ _).1
  have hk : HasRate (fun n L => moves L (depth c n j)) (exponent c j) :=
    vol.mono fun n L => Nat.le_of_succ_le (counters n L _ _).2.1
  have w : HasRate (width j c X) 0 := by
    unfold width
    simp only [Moves.bits_eq]
    exact ((((length_rate.add rank_rate).add InputBounds.W_rate).add
      SpineBudget.coefficients_rate).add x).add (size_rate vol)
  have ext : HasRate (growth j c) (exponent c j) := extra_rate pos hr hk
  have all : HasRate (room j c) 1 :=
    (LinkRate.scale_rate 3 power_rate).add (ext.raise (range fit j).2.le)
  refine ⟨w,digits_rate x,?_,ext,all,endBits_rate x all⟩
  cases j
  · exact coldFee_rate pos vol hr w
  · exact hotFee_rate pos vol w

theorem original_rates (fit : Fits c ρ δ) (x : HasRate X 0) :
    HasRate (price .cold c X) (1-alpha c) ∧ HasRate (price .hot c X) (1-gamma c) ∧
    HasRate (room .cold c) 1 ∧ HasRate (room .hot c) 1 ∧
    HasRate (pointer .cold c X) 0 ∧ HasRate (pointer .hot c X) 0 ∧ HasRate (digits X) 0 := by
  have first := rates fit x .cold
  have second := rates fit x .hot
  exact ⟨first.time,second.time,first.allocation,second.allocation,
    first.address,second.address,first.signed⟩

theorem room_iff (fit : Fits c ρ δ) (j : Mode) (r : ℝ) :
    HasRate (room j c) r ↔ 1 ≤ r := by
  refine ⟨fun h => power_required h (fun n => ?_), fun le =>
    (rates fit (const_rate 0) j).allocation.raise le⟩
  exact (show Nat.pow 2 n ≤ dictionaries n from Nat.le_mul_of_pos_left _ (by decide)).trans
    (Nat.le_add_right ..)

#print axioms roots
#print axioms moves
#print axioms volume
#print axioms price
#print axioms growth
#print axioms room
#print axioms pointer
#print axioms digits
#print axioms volume_le
#print axioms rates
#print axioms original_rates
#print axioms room_iff

end CVPRelease.RootFee
