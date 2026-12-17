import ExactCVP.ReleaseFront
import ExactCVP.ReleaseRegime
import ExactCVP.ReleaseCover
import ExactCVP.ReleaseForestInput
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseRecPlan

/-! Integer parameters, the physical interface and size estimates for a batch. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Only these eight natural words are read on entry. The last one is a bit. -/
structure Args where
  n : ℕ
  l : ℕ
  d : ℕ
  a : ℕ
  i : ℕ
  b : ℕ
  f : ℕ
  aux : Bool

namespace Args

variable (x : Args)

def Valid := 0 < x.n ∧ 15*x.d ≤ x.l

def ell := Regime.logarithm x.n
def w := Regime.pad x.n
def tail := x.l - 15*x.d
def levels := 24*x.ell*x.i
def j := x.levels - 1
def arrivalExp := x.l-x.d+4*x.w
def capExp := x.a+19*x.d+4*x.w
def arrivals := Front.arrivals x.l x.d x.w
def cap := Front.cap x.a x.d x.w
def original := ForestInput.count x.n x.b
def auxiliary := Cover.repetitions x.l x.w (x.b+x.ell)
def reps := if x.aux then x.auxiliary else x.original
def slots := x.reps*x.cap
def frontier := x.f + x.slots*x.l

/-- The address of the first free word contributes only its bit length. -/
def scale := 40 + 2*x.n + x.l + x.d + x.a + x.i + x.b + ScalarBounds.bits x.f
def width := 32*x.scale

theorem scale_eq : x.scale = 40 + 2*x.n + x.l + x.d + x.a + x.i + x.b + x.f.size := by
  rw [scale, ScalarBounds.bits_eq_size]

theorem ell_eq : x.ell = (2*x.n-1).size := ScalarBounds.bits_eq_size _
theorem ell_le : x.ell ≤ 2*x.n := by rw [ell_eq]; exact (Setup.size_self _).trans (Nat.sub_le ..)

theorem ell_pos (h : x.Valid) : 0 < x.ell := by
  rw [ell_eq, Nat.size_pos]
  have := h.1
  omega

theorem w_eq (h : x.Valid) : x.w = (x.n-1)/x.ell + 1 := by
  exact ite_eq_right (Nat.ne_of_gt h.1)

theorem w_le : x.w ≤ x.n := by
  unfold w Regime.pad
  split
  · exact Nat.zero_le _
  · have := Nat.div_le_self (x.n-1) (Regime.logarithm x.n)
    omega

theorem w_pos (h : x.Valid) : 0 < x.w := by rw [x.w_eq h]; exact Nat.succ_pos _

theorem split_eq (h : x.Valid) : 15*x.d + x.tail = x.l := Nat.add_sub_of_le h.2

theorem levels_eq (h : x.Valid) (hi : 0 < x.i) : x.j + 1 = 24*x.ell*x.i :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (x.ell_pos h)) hi)

theorem arrivals_eq : x.arrivals = 2^x.arrivalExp := rfl
theorem cap_eq : x.cap = 2^x.capExp := rfl

theorem reps_eq : (1-x.aux.toNat)*x.original + x.aux.toNat*x.auxiliary = x.reps := by
  unfold reps
  cases x.aux <;> simp

theorem reps_pos : 0 < x.reps := by
  unfold reps auxiliary Cover.repetitions original ForestInput.count
  simp only [Nat.pow_eq]
  split <;> positivity

theorem arrival_bound : x.arrivalExp + 1 ≤ 4*x.scale := by
  have := x.w_le
  unfold arrivalExp scale
  omega

theorem cap_bound : x.capExp + 1 ≤ 19*x.scale := by
  have := x.w_le
  unfold capExp scale
  omega

theorem original_bits : x.original.size ≤ 2*x.scale := by
  have h := ScalarBounds.size_mul (show (32:ℕ).size ≤ 6 by decide)
    (Setup.size_self (x.n + (x.b+2)))
  exact h.trans (by unfold scale; omega)

theorem auxiliary_bits : x.auxiliary.size ≤ 4*x.scale := by
  have h := ScalarBounds.size_mul
    (ScalarBounds.size_mul (show (16:ℕ).size ≤ 5 by decide) (show (2^x.w : ℕ).size ≤ x.w+1 from Nat.size_pow.le))
    (Setup.size_self (x.l+x.w+(x.b+x.ell)+1))
  have := x.ell_le
  have := x.w_le
  exact h.trans (by unfold scale; omega)

theorem reps_bits : x.reps.size ≤ 4*x.scale := by
  unfold reps
  split
  · exact x.auxiliary_bits
  · have := x.original_bits
    omega

theorem arrivals_bits : x.arrivals.size ≤ 4*x.scale := by
  rw [arrivals_eq, Nat.size_pow]
  exact x.arrival_bound

theorem cap_bits : x.cap.size ≤ 19*x.scale := by
  rw [cap_eq, Nat.size_pow]
  exact x.cap_bound

theorem slots_bits : x.slots.size ≤ 23*x.scale :=
  (ScalarBounds.size_mul x.reps_bits x.cap_bits).trans (by omega)

theorem length_bits : (x.slots*x.l).size ≤ 24*x.scale :=
  (ScalarBounds.size_mul x.slots_bits (Setup.size_self x.l)).trans (by unfold scale; omega)

/-- Even the exclusive endpoint of the full concatenation fits in a linear word budget. -/
theorem frontier_bits : x.frontier.size ≤ 24*x.scale+1 :=
  ScalarBounds.size_add (by rw [scale_eq]; omega) x.length_bits

theorem address_bits {p : ℕ} (hp : p ≤ x.frontier) : p.size ≤ x.width :=
  (Nat.size_le_size hp).trans (x.frontier_bits.trans (by unfold width scale; omega))

end Args

structure Input (x : Args) (m : LinftySVP.Algorithm.Memory) : Prop where
  rank : m 140 = x.n
  current : m 141 = x.l
  depth : m 142 = x.d
  exponent : m 143 = x.a
  index : m 144 = x.i
  confidence : m 145 = x.b
  pointer : m 146 = x.f
  mode : m 147 = x.aux.toNat

/-- The live tree descriptor and the empty concatenation descriptor. -/
structure Header (x : Args) (m : LinftySVP.Algorithm.Memory) : Prop where
  split : m 100 = x.d
  suffix : m 101 = x.tail
  inner : m 102 = x.j
  records : m 103 = x.arrivals
  limit : m 116 = x.cap
  used : m 117 = 0
  base : m 118 = x.f
  remaining : m 119 = x.reps
  free : m 113 = x.frontier

end CVPRelease.ForestArgs
