import ExactCVP.ReleaseTabAllocateFrame

/-!
# Time in the actual count and the lengths of the live words

The only factor using the numerical count is u+1. The payload width is
computed from the three input arrays and the four scalar words. The
address allowance includes the end of the host placement.
-/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

def ticks (m l u b k : ℕ) := 20 + TabSelect.ticks m l u b k
def rate (m l w bu : ℕ) := 20 + TabSelect.rate m l w bu

def address (F pc l u : ℕ) :=
  digits F + digits pc + 5*digits u + 2*digits l + 10

def wordLimit (F pc m l u w : ℕ) :=
  TabSelect.wordBound l w (digits m) (digits l) (digits u) (address F pc l u)

def timeBound (F pc m l u w : ℕ) :=
  TabSelect.bitCost m l u w (address F pc l u) (rate m l w (digits u))

theorem rate_eq (m l w bu : ℕ) :
    rate m l w bu =
      20 + ((12 + 16*l + 7*w + (65*((w+1)*l) + 9*l + 8*l + 95 + 6*w)) +
        ((23 + 7*bu) + (17*((m+1)*(l+1)) + (16*l + 5*bu + 32)))) := rfl

theorem time_formula (F pc m l u w : ℕ) :
    timeBound F pc m l u w =
      (u+1) * ((1 + 3*address F pc l u + (wordLimit F pc m l u w + 1)^2) *
        rate m l w (digits u)) := by
  unfold timeBound TabSelect.bitCost TabSelect.tickPrice wordLimit
  rw [Nat.mul_left_comm]
  rfl

theorem address_bound (F pc l u : ℕ) :
    addressBits (max (top F u l) (pc+461)) ≤ address F pc l u := by
  have := TrimRAM.size_prod u l
  have := TrimRAM.size_sum F u
  have := TrimRAM.size_sum (F+u) u
  have := TrimRAM.size_sum (F+u+u) u
  have := TrimRAM.size_sum (F+u+u+u) (u*l)
  have := TrimRAM.size_sum (F+u+u+u+u*l) (u*l)
  have := TrimRAM.size_sum pc 461
  have : Nat.size 461 = 9 := by decide
  change Nat.size (max _ _) ≤ _
  simp only [address, TabSelect.digits_eq]
  rcases le_total (top F u l) (pc+461) with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    unfold top output dense
    omega

theorem word_bound (F pc m l u w : ℕ) :
    ((window F m l u w).env (pc+461)).width ≤ wordLimit F pc m l u w := by
  rw [window, TabSelect.window_width]
  have := address_bound F pc l u
  simp only [wordLimit, TabSelect.wordBound, TabSelect.digits_eq]
  omega

theorem ticks_le (m l : ℕ) {u b k w : ℕ} (hk : k ≤ u) (hb : b ≤ w) :
    ticks m l u b k ≤ (u+1)*rate m l w u.size := by
  rw [ticks, rate, Nat.mul_add, Nat.add_mul, one_mul]
  exact Nat.add_le_add (Nat.le_add_left ..) (TabSelect.ticks_le m l hk hb)

theorem rate_le (F pc m l u w : ℕ) :
    (u+1)*rate m l w u.size ≤ timeBound F pc m l u w := by
  rw [timeBound, TabSelect.digits_eq u, TabSelect.bitCost]
  exact Nat.le_mul_of_pos_left _ (by unfold TabSelect.tickPrice; omega)

variable {P : Program} {a z : State} {F m l u w j cap : ℕ} {E : Finset ℕ}

/-- This specializes the generic paid placement theorem to the smaller
frontier and the full program, with no bound on the host or start time. -/
theorem limits
    (h : TabSelect.Charged (top F u l) (a.pc+461) m l u w (rate m l w u.size)
      caller P a z j cap E) :
    PrefixBounds P a j (top F u l) (wordLimit F a.pc m l u w) ∧
    z.time ≤ a.time + timeBound F a.pc m l u w ∧
    FlagImage.Local P a z (timeBound F a.pc m l u w) := by
  have price : z.time ≤ a.time + timeBound F a.pc m l u w := by
    rw [timeBound, TabSelect.digits_eq]
    exact h.cost.trans (Nat.add_le_add_left (TabSelect.cost_mono (address_bound ..) ..) _)
  exact ⟨h.span.prefix.mono le_rfl (word_bound ..), price,
    ⟨⟨j, h.steps.trans (rate_le ..), h.path⟩, price, h.live⟩⟩

#print axioms ticks
#print axioms rate
#print axioms address
#print axioms wordLimit
#print axioms timeBound
#print axioms ticks_le
#print axioms time_formula
#print axioms limits

end CVPRelease.TabAllocate
