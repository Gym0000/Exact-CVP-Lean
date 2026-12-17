import ExactCVP.ReleaseCleanSetupGate

/-! # Binary widths and logarithmic RAM charge -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

def width (D : Descriptor) (u m n w : ℕ) :=
  gateWidth D u + 3*(ScoreRAM.scoreWidth w m n +
    D.e.natAbs.size + D.b.natAbs.size + D.q.natAbs.size) + n.size + 10

def window (D : Descriptor) (u m n w : ℕ) :=
  WinnerRAM.window (nextFree D u n) (width D u m n w)

def addressBudget (D : Descriptor) (u m n L : ℕ) :=
  D.free.size + m.size + n.size + u.size + n + L.size + 12

def wordBound (D : Descriptor) (u m n w L : ℕ) :=
  width D u m n w + addressBudget D u m n L + 2

theorem width_gate : gateWidth D u ≤ (window D u m n w).width := by
  change gateWidth D u ≤ width D u m n w
  unfold width
  omega

theorem width_joint :
    CleanJoint.width (params (limited D u) u n) w m n ≤ (window D u m n w).width := by
  change exponent (limited D u) + 3*(ScoreRAM.scoreWidth w m n +
    D.e.natAbs.size + D.b.natAbs.size + D.q.natAbs.size) + n.size + 10 ≤ width D u m n w
  rw [limited_exp, width, gateWidth]
  omega

theorem endpoint_bits (D : Descriptor) (u m n : ℕ) :
    (nextFree D u n).size ≤ D.free.size + m.size + n.size + u.size + n + 12 := by
  apply Nat.le_trans _ (CleanJoint.endpoint_bits D.free u m n)
  apply Nat.size_le_size
  rw [nextFree_eq]
  unfold CleanJoint.endpoint CleanJoint.dest Represent.endpoint ParityKeys.endpoint
  omega

theorem address_bits :
    (max (window D u m n w).hi L).size ≤ addressBudget D u m n L := by
  change (max (nextFree D u n) L).size ≤ _
  have := endpoint_bits D u m n
  unfold addressBudget
  rcases max_choice (nextFree D u n) L with h | h <;> rw [h] <;> omega

theorem word_bits : ((window D u m n w).env L).width ≤ wordBound D u m n w L :=
  Nat.add_le_add_right (Nat.add_le_add_left (address_bits (w := w)) _) _

def ticks (D : Descriptor) (u m n : ℕ) :=
  limitTicks u + exactTicks (limited D u) u m n

/-- A polynomial in m, n and the binary length of u. -/
def rate (u m n : ℕ) :=
  limitTicks u + setupTicks n + (Represent.rate m n + 34 + (16*n + 5*u.size + 32))

theorem ticks_le (D : Descriptor) (u m n : ℕ) :
    ticks D u m n ≤ (u+1)*rate u m n := by
  rw [ticks, exactTicks, CleanJoint.ticks, ← Nat.add_assoc, rate, Nat.mul_add]
  apply Nat.add_le_add
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos u)
  · apply Nat.mul_le_mul_left
    change Represent.rate m n + 34 + (16*n + 5*exponent (limited D u) + 32) ≤ _
    rw [limited_exp]
    omega

def timeBound (D : Descriptor) (u m n w L : ℕ) :=
  (u+1)*(rate u m n * ParityKeys.priceFor (width D u m n w) (addressBudget D u m n L))

theorem price_le :
    (window D u m n w).unit L * ticks D u m n ≤ timeBound D u m n w L := by
  rw [ParityKeys.price_eq, Nat.mul_comm, timeBound, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (ticks_le ..) (ParityKeys.price_mono address_bits)

noncomputable def writes (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) :=
  limitRegs ∪ exactWrites (limited D xs.length) A t X V xs

theorem space_bound (scale : Scaled A t D.e X V) (qpos : 0 < D.q) (xs : List (Coeff n)) :
    (writes D A t X V xs).card ≤ 158 + xs.length*(8+2*n) := by
  have bound := CleanJoint.space_bound (c := params (limited D xs.length) xs.length n)
    (X := X) (V := V) scale qpos (bases (limited D xs.length) xs.length n)
    (dst (limited D xs.length) xs.length n) xs
  have low : limitRegs.card + setupRegs.card ≤ 37 := by decide
  exact (Finset.card_union_le ..).trans
    ((Nat.add_le_add_left ((Finset.card_union_le ..).trans (Nat.add_le_add_left bound _)) _).trans
      (by omega))

#print axioms endpoint_bits
#print axioms word_bits
#print axioms ticks_le
#print axioms price_le
#print axioms space_bound

end CVPRelease.CleanSetup
