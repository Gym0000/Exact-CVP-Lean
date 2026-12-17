import ExactCVP.ReleaseTapeRAMCartridge

/-!
# Uniform cost bounds

The address width accounts for data addresses and physical jump targets.
No term proportional to the numeric value or the cardinality of the sample
space occurs in either time bound.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Including a one-past-the-end cursor and physical code addresses. -/
def addrWidth (p L codeLength : ℕ) := addressBits (max (p+L) codeLength)

/-- Polynomial in the number of bits and the address width. -/
def unitPrice (L A : ℕ) := 1 + 3*A + (L + A + 3)^2

def tapeCost (L A : ℕ) := unitPrice L A * (8*L+8)
def numberCost (L A : ℕ) := unitPrice L A * (17*L+15)

theorem unit_tight (p L n : ℕ) (high : 257 < p) :
    (Draw.tightWindow p L high).unit n = unitPrice L (addrWidth p L n) := rfl

theorem unitPrice_mono {L A B : ℕ} (h : A ≤ B) : unitPrice L A ≤ unitPrice L B :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _)

/-- Only logarithmic address overhead in the base, length and image size. -/
theorem addrWidth_le (p L n : ℕ) (high : 257 < p) :
    addrWidth p L n ≤ max (max (addressBits p) (addressBits L) + 1) (addressBits n) := by
  unfold addrWidth
  rcases le_total (p+L) n with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact (Draw.tight_address_bits p L high).trans (le_max_left _ _)

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State} {p L : ℕ}

/-- The whole prefix, including all partially written outputs, fits the
same additive clock and sparse peak budgets as the final state. -/
theorem tape_cost (high : 257 < p) (args : Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (image tapeText s.pc))
    {j : ℕ} (hj : j ≤ 8*L+8) {u : LinftySVP.Algorithm.State} (hu : u ∈ (run P j s).support) :
    let T := tapeCost L (addrWidth p L P.length)
    u.time ≤ s.time + T ∧ (WellFormed s → u.peak ≤ s.peak + 2*T) := by
  have h := tape_run (w := Draw.tightWindow p L high) high le_rfl args live placed
  rw [← tape_ticks] at hj
  have budget := (h.call.prefix_safe hj hu).2.2
  rw [tape_ticks, unit_tight] at budget
  exact budget

theorem number_cost (high : 257 < p) (args : Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (image numberText s.pc))
    {j : ℕ} (hj : j ≤ 17*L+15) {u : LinftySVP.Algorithm.State} (hu : u ∈ (run P j s).support) :
    let T := numberCost L (addrWidth p L P.length)
    u.time ≤ s.time + T ∧ (WellFormed s → u.peak ≤ s.peak + 2*T) := by
  obtain ⟨_, h⟩ := number_run (w := Draw.tightWindow p L high) high le_rfl le_rfl args live placed
  rw [← number_ticks] at hj
  have budget := (h.call.prefix_safe hj hu).2.2
  rw [number_ticks, unit_tight] at budget
  exact budget

/-- A common closed polynomial includes setup and the final halt. -/
def closedTime (L : ℕ) := unitPrice L (L+10) * (17*L+18) + 1
def closedSpace (L : ℕ) := 3*(L+1)^2 + 2*closedTime L

def rawWindow (L : ℕ) := Draw.tightWindow 258 L (by decide)

theorem raw_unit_le (L : ℕ) {n : ℕ} (hn : n ≤ 258) :
    (rawWindow L).unit n ≤ unitPrice L (L+10) := by
  rw [rawWindow, unit_tight]
  apply unitPrice_mono
  have h := addrWidth_le 258 L n (by decide)
  have a : addressBits 258 = 9 := rfl
  have b : addressBits L ≤ L := Nat.size_le.mpr Nat.lt_two_pow_self
  have c : addressBits n ≤ addressBits 258 := Nat.size_le_size hn
  omega

theorem close_poly {α : Type} {μ : PMF α} {out : α → LinftySVP.Algorithm.State}
    {W : Finset ℕ} {x : List Bool} {k d : ℕ}
    (h : Call (rawWindow x.length) P (init (loadBits x)) k d W μ out)
    (all : ∀ a, a ∈ μ.support) (halt : P[d]? = some .halt)
    (code : P.length ≤ 258) (steps : k ≤ 17*x.length+18) :
    Closed P x (k+1) (closedTime x.length) μ (stop ∘ out) := by
  have c := h.close all halt
  have price : (rawWindow x.length).unit P.length * k + 1 ≤ closedTime x.length :=
    Nat.add_le_add_right (Nat.mul_le_mul (raw_unit_le _ code) steps) 1
  exact ⟨c.law, c.halted, fun a => (c.time a).trans price,
    fun a => (c.peak a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _)⟩

end CVPRelease.TapeRAM
