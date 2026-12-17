import ExactCVP.ReleaseVoteRateCall

/-!
# Finite overhead of entering and voting

A single size parameter controls all widths. The sharper split estimate
charges a cubic polynomial on the square of the side and only a quadratic
polynomial on guest time. The input length never multiplies guest time.
-/

namespace CVPRelease.VoteRate

open LinftySVP.Algorithm
open VoteEnter (guestCharge charge window capacity)

/-- The arguments are height, bank and PC widths, guest text length,
width of the guest time and width of the side, respectively. -/
def inputSize (h f c n b s : ℕ) : ℕ :=
  1 + h + f + c + n + b + s

/-- Hashing and encoding at the physical window price per instruction. -/
def entryFactor (u : ℕ) : ℕ :=
  844*u * (1 + 3*u + Nat.pow (111*u+2) 2)

/-- Only the simulation and its return depend on guest time. -/
def workFactor (u : ℕ) : ℕ :=
  16*(u+12) * (17188*u + 79825)

/-- The cubic coefficient pays for entry, repeated loading, one extra
observation per trial, loop control and the final comparison. -/
def coefficient (u : ℕ) : ℕ :=
  entryFactor u + 16*(u+12) * ((712*u + 4956)*(97*u) + (17188*u + 79825) + (14*u + 324))

variable {F p pc n l t u P h : ℕ} {Z : Program} {T : ℕ → ℕ}

theorem workFactor_le (u : ℕ) : workFactor u ≤ coefficient u := by
  unfold workFactor coefficient
  exact (Nat.mul_le_mul_left (16*(u+12)) (by omega)).trans (Nat.le_add_left ..)

/-- These bounds include height zero, whose precision is twelve. -/
theorem vote_sizes (h : ℕ) :
    0 < Vote.repetitions (Signed.precision h) ∧
    Vote.repetitions (Signed.precision h) ≤ 16*(h+13) ∧
    Nat.log 2 (Vote.repetitions (Signed.precision h)) ≤ h+7 := by
  rw [TilePrice.repetitions_eq]
  have small : h.log2 ≤ h := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
  refine ⟨by omega, by omega, ?_⟩
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by omega)
  rw [show (h+7).succ = h+8 by omega, pow_add]
  have := Nat.lt_two_pow_self (n := h)
  omega

/-- The actual majority loop, including its encoded absolute branches. -/
theorem repeat_time_le (fit : l + 1 ≤ F) (ptr : p ≤ F)
    (size : 1 + h + addressBits F + addressBits pc + n + addressBits t ≤ u) :
    Repeat.time F p pc n l t (Vote.repetitions (Signed.precision h)) ≤
      16*(u+12) * ((712*u + 4956)*(l+1) + (17188*u + 79825)*(t+1) + (14*u + 324)) := by
  obtain ⟨pos, count, width⟩ := vote_sizes h
  have endPC := end_bits pc n
  have addr : addressBits p ≤ addressBits F := Nat.size_le_size ptr
  have call := bool_time_le (pc := pc) (n := n) (t := t) (u := u) fit (by omega)
  apply (Repeat.time_linear _ _ _ _ _ _ _ pos).trans
  exact Nat.mul_le_mul (by omega) (by omega)

theorem side_bits (hp : 2 ≤ P) : 1 + P.log2 ≤ P.size := by
  have : P.log2 < P.size := Nat.lt_size.mpr (Nat.log2_self_le (by omega))
  omega

theorem capacity_bound (hp : 2 ≤ P) (side : P.size ≤ u) :
    capacity P - 1 + 1 = capacity P ∧ capacity P ≤ 97*u * P^2 := by
  constructor
  · rw [VoteEnter.capacity_eq]
    omega
  · refine (VoteEnter.capacity_le hp).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((side_bits hp).trans side))

/-- The window's high address is the exclusive end of the wire. The PC
is the absolute vote entry, hence also a limit for the preceding text. -/
theorem entry_bound (hp : 2 ≤ P) (room : p + capacity P ≤ F)
    (size : 1 + h + addressBits F + addressBits pc + P.size ≤ u) :
    (charge (window h P p) pc P).ticks ≤ (charge (window h P p) pc P).time ∧
    (charge (window h P p) pc P).time ≤ entryFactor u * P^2 := by
  have side := side_bits hp
  have addr : addressBits (max (window h P p).hi pc) + 1 ≤ u := by
    change addressBits (max (p + capacity P) pc) + 1 ≤ u
    rcases le_total (p + capacity P) pc with hi | hi
    · rw [max_eq_right hi]
      omega
    · rw [max_eq_left hi]
      have : addressBits (p + capacity P) ≤ addressBits F := Nat.size_le_size room
      omega
  have width : (window h P p).width ≤ 110*u := by
    change VoteEnter.width h P ≤ _
    rw [VoteEnter.width_eq]
    omega
  rw [VoteEnter.charge_time]
  constructor
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · have ticks : VoteEnter.ticks P ≤ 844*u * P^2 := by
      refine (VoteEnter.ticks_le hp).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    rw [entryFactor, mul_right_comm, mul_comm (844*u*P^2)]
    exact Nat.mul_le_mul (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)) ticks

/-- Keep separate multipliers on the square and on guest work. The upper
bound `u` can be chosen uniformly over unrelated inputs and placements. -/
theorem finite_split (hp : 2 ≤ P) (room : p + capacity P ≤ F)
    (size : inputSize h (addressBits F) (addressBits pc) Z.length (addressBits (T P)) P.size ≤ u) :
    let g := guestCharge Z T (Signed.precision h) F p pc P
    let e := charge (window h P p) pc P
    g.ticks + e.ticks ≤ g.time + e.time ∧
    g.time + e.time ≤ coefficient u * P^2 + workFactor u * T P := by
  intro g e
  unfold inputSize at size
  obtain ⟨ticks, entry⟩ := entry_bound (h := h) (pc := pc) (u := u) hp room (by omega)
  obtain ⟨header, cap⟩ := capacity_bound (u := u) hp (by omega)
  have guest : g.time ≤
      16*(u+12) * ((712*u + 4956)*(capacity P) + (17188*u + 79825)*(T P+1) + (14*u + 324)) := by
    have fit : capacity P - 1 + 1 ≤ F := by omega
    have rep := repeat_time_le (h := h) (pc := pc) (n := Z.length) (t := T P) (u := u)
      fit (show p ≤ F by omega) (by omega)
    rw [header] at rep
    exact rep
  have sq : 0 < P^2 := Nat.pow_pos (by omega)
  refine ⟨Nat.add_le_add (repeat_steps_le_time ..) ticks, ?_⟩
  calc
    _ ≤ 16*(u+12) * ((712*u + 4956)*(97*u * P^2) +
          (17188*u + 79825)*(T P + P^2) + (14*u + 324)*P^2) + entryFactor u * P^2 :=
      Nat.add_le_add (guest.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ cap) (Nat.mul_le_mul_left _ (by omega)))
        (Nat.le_mul_of_pos_right _ sq)))) entry
    _ = _ := by unfold coefficient workFactor; ring

/-- Joint finite clock and fuel bound for the two original physical
charges. No assumption on the solver, the wire contents or the height. -/
theorem finite_bound (Z : Program) (T : ℕ → ℕ) (h pc : ℕ)
    (hp : 2 ≤ P) (room : p + capacity P ≤ F) :
    let g := guestCharge Z T (Signed.precision h) F p pc P
    let e := charge (window h P p) pc P
    let u := 1 + h + addressBits F + addressBits pc + Z.length + addressBits (T P) + P.size
    g.time + e.time ≤ coefficient u * (P^2 + T P) ∧
    g.ticks + e.ticks ≤ coefficient u * (P^2 + T P) := by
  intro g e u
  obtain ⟨ticks, time⟩ := finite_split (Z := Z) (T := T) (h := h) (pc := pc) (u := u)
    hp room le_rfl
  have bound : g.time + e.time ≤ coefficient u * (P^2 + T P) := by
    rw [Nat.mul_add]
    exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (workFactor_le u)) _)
  exact ⟨bound, ticks.trans bound⟩

#print axioms inputSize
#print axioms entryFactor
#print axioms workFactor
#print axioms coefficient
#print axioms workFactor_le
#print axioms vote_sizes
#print axioms repeat_time_le
#print axioms side_bits
#print axioms capacity_bound
#print axioms entry_bound
#print axioms finite_split
#print axioms finite_bound

end CVPRelease.VoteRate
