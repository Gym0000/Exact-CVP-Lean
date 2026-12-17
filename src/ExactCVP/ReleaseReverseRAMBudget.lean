import ExactCVP.ReleaseReverseRAMStatus

/-!
# Polynomial meters for an arbitrary host

Only the bit lengths of the four array bases and the entry PC are
charged for placement. The host can have arbitrary trailing code.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

def baseBits (a : Bases) (pc : ℕ) :=
  max (max (ScalarBounds.bits a.rows) (ScalarBounds.bits a.vec))
    (max (max (ScalarBounds.bits a.qs) (ScalarBounds.bits a.src)) (ScalarBounds.bits pc))

def addressBudget (A n w p : ℕ) := A + 3*n + w + 6*p + 80
def wordBudget (A n w p H Y : ℕ) := width n H Y p + addressBudget A n w p + 2
def timeBudget (A n w p H Y : ℕ) :=
  charge (addressBudget A n w p) (width n H Y p) (ticks n n H Y p)
def spaceBudget (A n w p H Y : ℕ) :=
  extraSpace n (addressBudget A n w p) (wordBudget A n w p H Y)

theorem width_eq (n H Y p : ℕ) :
    width n H Y p =
      let t := Y + (n^2 + 2*n*H + n*p + 5*n + 2*H + 2) + p
      4096 * (10*t+94)^2 + 10*(5*t+44) +
        (4096 * (10*t+94)^2 + 20*(5*t+44) + 2)^2 + 1 := by
  rw [width, centerGrowth_eq, ScalarLoop.width_eq]

theorem ticks_le {k n : ℕ} (hk : k ≤ n) (H Y p : ℕ) :
    ticks n k H Y p ≤ ticks n n H Y p := by
  rw [ticks_eq, ticks_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

theorem ticks_polynomial (n H Y p : ℕ) :
    ticks n n H Y p =
      let B := Y + (n^2 + 2*n*H + n*p + 5*n + 2*H + 2)
      9 + n * (25*n + 12*B + 73 +
        (20*B + 21*p + 325 + 774840978 * (p+3)^2 * (9*B + 639*p + 8392))) := by
  rw [ticks_eq, centerGrowth_eq]
  rfl

variable {n k w p H Y A : ℕ} {a : Bases}

/-- The chunk reservation affects addresses via its bit length. -/
theorem address_le (hk : k ≤ n) (hp : 1 ≤ p) (a : Bases) (pc H Y : ℕ) :
    addressBits (max (window a n k w p H Y).hi (pc+383)) ≤ addressBudget (baseBits a pc) n w p := by
  let B := baseBits a pc + 3*n + w + 6*p + 79
  have base : a.rows.size ≤ B ∧ a.vec.size ≤ B ∧ a.qs.size ≤ B ∧ a.src.size ≤ B ∧ pc.size ≤ B := by
    simp only [B, baseBits, ScalarBounds.bits_eq_size]
    omega
  have rows : (k*(2+2*n)).size ≤ B :=
    (ScalarBounds.size_mul (Setup.size_self k) (Setup.size_self _)).trans (by unfold B; omega)
  have tape : (tapeBits k w p).size ≤ B := by
    have stride := ScalarBounds.size_mul (ScalarBounds.attempts_size hp) (Setup.size_self (w+4*p+42))
    exact (ScalarBounds.size_mul (Setup.size_self k) stride).trans (by unfold B; omega)
  have len : n.size ≤ B := (Setup.size_self _).trans (by unfold B; omega)
  have pairs : (2*k).size ≤ B := (Setup.size_self _).trans (by unfold B; omega)
  have code : Nat.size 383 ≤ B := (show Nat.size 383 ≤ 9 by decide).trans (by unfold B; omega)
  have lift {i j : ℕ} (hi : i.size ≤ B+1) (hj : j.size ≤ B+1) : (max i j).size ≤ B+1 := by
    rcases le_total i j with he | he
    · rwa [max_eq_right he]
    · rwa [max_eq_left he]
  obtain ⟨r, v, q, t, c⟩ := base
  exact lift (lift (lift (ScalarBounds.size_add r rows) (ScalarBounds.size_add v len))
    (lift (ScalarBounds.size_add q pairs) (ScalarBounds.size_add t tape)))
    (ScalarBounds.size_add c code)

theorem word_le (hk : k ≤ n) (hp : 1 ≤ p) (a : Bases) (pc H Y : ℕ) :
    ((window a n k w p H Y).env 383).width ≤ wordBudget (baseBits a pc) n w p H Y := by
  have h := (Nat.size_le_size (max_le_max_left (window a n k w p H Y).hi
    (Nat.le_add_left 383 pc))).trans (address_le hk hp a pc H Y)
  exact Nat.add_le_add_right (Nat.add_le_add_left h _) _

theorem charge_mono {A' B f f' : ℕ} (ha : A ≤ A') (hf : f ≤ f') :
    charge A B f ≤ charge A' B f' := by
  unfold charge
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _)
    (Nat.pow_le_pow_left (by omega) _)) hf

theorem extra_mono {A' t t' : ℕ} (hk : k ≤ n) (ha : A ≤ A') (ht : t ≤ t') :
    extraSpace k A t ≤ extraSpace n A' t' :=
  Nat.mul_le_mul (by omega) (by omega)

variable {d r D fuel : ℕ} {x : Problem d r D k w p} {P : Program} {s z : State}

/-- Specialize the price to the actual fragment end, including jumps
to its one-past-the-end address. No bound on the host length is needed. -/
theorem Execution.budget
    (e : Execution (window a (15*d+r) k w p H Y) (s.pc+383) P s z x a H Y fuel)
    (hp : 1 ≤ p) :
    let A := baseBits a s.pc
    let n := 15*d+r
    fuel ≤ ticks n n H Y p ∧ z.time ≤ s.time + timeBudget A n w p H Y ∧
      z.peak ≤ max s.peak (space s.mem + spaceBudget A n w p H Y) := by
  have addr := address_le (w := w) x.hk hp a s.pc H Y
  have localAddr := (Nat.size_le_size (le_max_left _ _)).trans addr
  have bound := ticks_le x.hk H Y p
  exact ⟨e.count.trans bound, e.time.trans (Nat.add_le_add_left (charge_mono addr bound) _),
    e.peak.trans (max_le_max_left _ (Nat.add_le_add_left
      (extra_mono x.hk localAddr (word_le x.hk hp a s.pc H Y)) _))⟩

#print axioms baseBits
#print axioms timeBudget
#print axioms wordBudget
#print axioms spaceBudget
#print axioms address_le
#print axioms Execution.budget

end CVPRelease.ReverseRAM
