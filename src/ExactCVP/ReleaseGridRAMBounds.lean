import ExactCVP.ReleaseGridRAMSpace

/-! # Polynomial budgets from the original fields and address lengths -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open Grid (entryBits)

variable {W : Window} {P : Program} {x y z v : State} {s u : Memory}
  {m n g p d l k j : ℕ} {A : Basis m n} {log : Log}

open DenomRAM (addrLen addrLen_eq)

/-- The window is an accounting device. No window field is read by the program. -/
def highWater (m n g p d : ℕ) := max (p+2*(m*n)) (d+2*count m n g)

def window (m n g p d : ℕ) : Window :=
  ⟨258, highWater m n g p d, wordBound m n g, by decide⟩

theorem layout (src : 257 < p) (dst : 257 < d)
    (sep : Disjoint (rg p (2*(m*n))) (rg d (2*count m n g))) :
    Layout (window m n g p d) m n g p d :=
  ⟨src, dst, le_max_left .., le_max_right .., sep, le_rfl⟩

theorem count_mono {w : ℕ} (h : g ≤ w) : count m n g ≤ count m n w := by
  unfold count last Grid.steps Grid.matrixHeight Grid.height Grid.denomBits
  gcongr

theorem word_mono {w : ℕ} (h : g ≤ w) : wordBound m n g ≤ wordBound m n w := by
  unfold wordBound Grid.storedBits count last Grid.steps Grid.matrixHeight Grid.height Grid.denomBits
  gcongr

theorem ticks_mono {w : ℕ} (h : g ≤ w) : ticks m n g ≤ ticks m n w := by
  rw [ticks_eq, ticks_eq]
  unfold exponent last Grid.steps Grid.matrixHeight Grid.height Grid.denomBits
  gcongr

/-- All arithmetic in these two bounds is addition and multiplication.
Their total degrees are at most five and four respectively. -/
theorem polynomials (m n w : ℕ) :
    let D := 1+m*(2+n*w)
    let H := D+n+(2+n+(m+w))
    let N := 2*n*H
    wordBound m n w = m+6*n+w+2*(m*n)+n*w+H+(N+1)+2*(H+1+(2*n+1)*N)+10 ∧
    ticks m n w = 2*(m*n)*(7*w+29)+6*(D+n)+10*N+51 :=
  ⟨rfl, ticks_eq ..⟩

/-- No caller bit estimate is needed. One can also charge to the length
of the original canonical signed encoding, with no header or target. -/
theorem intrinsic (A : Basis m n) :
    entryBits A ≤ (CVPBase.Encoding.encode (fields A)).length := by
  rw [← fields_bits]
  generalize fields A = xs
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z xs ih =>
    change max z.natAbs.size (widest xs) ≤ _
    rw [Wire.encode_length_cons]
    omega

theorem bits_of_fields (A : Basis m n) {w : ℕ} :
    entryBits A ≤ w ↔ ∀ z ∈ fields A, bits z ≤ w := by
  rw [← fields_bits, widest_le]

theorem public_bits (A : Basis m n) (t : Fin m → ℚ) :
    entryBits A ≤ (Spec.cvpBits A t).length := by
  apply (intrinsic A).trans
  have h : (CVPBase.Encoding.encode (fields A)).length =
      ∑ i, ∑ j, Wire.fractionLength (A i j) := Wire.encode_rows_length A
  rw [h, Wire.cvpBits_length]
  omega

/-- A polynomial address allowance. The argument a counts the bits of the
two base pointers. The actual price always uses the logarithmic lengths. -/
def addrBudget (m n w a : ℕ) := a + 2*(m*n) + 2*count m n w + 2

def tempBudget (m n w a : ℕ) :=
  2*(wordBound m n w + addrBudget m n w a + 2)+1

def timeBudget (m n w a c : ℕ) :=
  let r := addrBudget m n w a + c + 97
  let b := wordBound m n w + r + 3
  (1 + 3*r + b*b) * ticks m n w

def spaceBudget (m n w a : ℕ) :=
  (2*count m n w+19) * (addrBudget m n w a + tempBudget m n w a + 1)

theorem addr_plus (p k : ℕ) : addrLen (p+k) ≤ addrLen p + k + 1 := by
  rw [addrLen_eq, addrLen_eq]
  have a : bits (p : ℤ) ≤ addressBits p+k := Nat.le_add_right _ _
  have b : bits (k : ℤ) ≤ addressBits p+k := (Setup.size_self k).trans (Nat.le_add_left _ _)
  have h := LinftySVP.Algorithm.bits_add_bound _ _ a b
  rw [← Nat.cast_add] at h
  exact h

theorem addr_max (a b : ℕ) : addrLen (max a b) ≤ addrLen a + addrLen b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem addr_budget {w : ℕ} (h : g ≤ w) :
    addrLen (highWater m n g p d) ≤ addrBudget m n w (addrLen p + addrLen d) := by
  apply (addr_max ..).trans
  have := count_mono (m := m) (n := n) h
  have := addr_plus p (2*(m*n))
  have := addr_plus d (2*count m n g)
  unfold addrBudget
  omega

theorem original_budgets {w : ℕ} (m n p d pc : ℕ) (h : g ≤ w) :
    let hi := highWater m n g p d
    let b := wordBound m n g
    let a := addrLen p + addrLen d
    ticks m n g ≤ ticks m n w ∧
    tempBits hi b ≤ tempBudget m n w a ∧
    charge hi (pc+96) b (ticks m n g) ≤ timeBudget m n w a (addrLen pc) ∧
    extraSpace hi b (count m n g) ≤ spaceBudget m n w a := by
  intro hi b a
  have addr : addrLen hi ≤ addrBudget m n w a := addr_budget h
  have data : b ≤ wordBound m n w := word_mono h
  have temp : tempBits hi b ≤ tempBudget m n w a := by
    unfold tempBits operandBits tempBudget
    omega
  have lim : addrLen (max hi (pc+96)) ≤ addrBudget m n w a + addrLen pc + 97 := by
    have := addr_max hi (pc+96)
    have := addr_plus pc 96
    omega
  have tick := ticks_mono (m := m) (n := n) h
  have num := count_mono (m := m) (n := n) h
  refine ⟨tick, temp, ?_, ?_⟩
  · dsimp only [charge, timeBudget]
    gcongr
  · unfold extraSpace spaceBudget
    gcongr

/-- Real elapsed time, every written word and peak storage are bounded
using the bit length of the original fields, plus pointer and PC lengths. -/
theorem Placed.polynomial {w : ℕ} (h : Placed (window m n (entryBits A) p d) P x z A p d log)
    (fit : entryBits A ≤ w) :
    let a := addrLen p + addrLen d
    log.length ≤ ticks m n w ∧ WriteBound P x log.length (tempBudget m n w a) ∧
    z.time ≤ x.time + timeBudget m n w a (addrLen x.pc) ∧
    z.peak ≤ max x.peak (LinftySVP.Algorithm.space x.mem + spaceBudget m n w a) := by
  obtain ⟨t, b, c, e⟩ := original_budgets m n p d x.pc fit
  exact ⟨h.cert.duration.trans t,
    fun j hj v hv i fi a ha u hu => (h.temps j hj v hv i fi a ha u hu).trans b,
    h.time.trans (Nat.add_le_add_left c _),
    h.peak.trans (max_le_max le_rfl (Nat.add_le_add_left e _))⟩

#print axioms window
#print axioms highWater
#print axioms addrBudget
#print axioms tempBudget
#print axioms timeBudget
#print axioms spaceBudget
#print axioms intrinsic
#print axioms Placed.polynomial

end CVPRelease.GridRAM
