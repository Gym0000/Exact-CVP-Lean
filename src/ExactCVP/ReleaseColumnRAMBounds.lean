import ExactCVP.ReleaseColumnRAMPlaced

/-!
# Linear clocks and widths, cubic fee and quadratic extra sparse space

The code ceiling is the address of the return instruction. At the public
placement its binary width is nine. No host suffix length is charged.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

open SafeStart (free)
variable {m n p l L k : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {x y z : State} {c : Schedule}

def workingWidth (L : ℕ) := 4*L+23
def extraSpace (L : ℕ) := (2*L+15)*(5*L+33)

def priceBound (L A : ℕ) := (1+3*A+Nat.pow (L+A+3) 2)*(34*L+31)

def feeAt (pc L : ℕ) := priceBound L (max (L+9) (DenomRAM.addrLen (pc+69)))

def fee (L : ℕ) := priceBound L (L+9)

theorem fee_public (L : ℕ) : feeAt 192 L = fee L := by
  rw [feeAt, show DenomRAM.addrLen (192+69) = 9 by decide, max_eq_left (by omega)]
  rfl

theorem price_poly {A S : ℕ} (le : L+1 ≤ S) (addr : A ≤ S+8) :
    priceBound L A ≤ 5848*S^3 := by
  have sq : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have lin : 1+3*A ≤ 28*S^2 := by omega
  have word : L+A+3 ≤ 12*S := by omega
  have total : 1+3*A+Nat.pow (L+A+3) 2 ≤ 172*S^2 :=
    (Nat.add_le_add lin (Nat.pow_le_pow_left word 2)).trans_eq (by ring)
  exact (Nat.mul_le_mul total (show 34*L+31 ≤ 34*S by omega)).trans_eq (by ring)

theorem feeAt_poly (pc L : ℕ) :
    feeAt pc L ≤ 5848*(L+DenomRAM.addrLen (pc+69)+1)^3 := by
  unfold feeAt
  exact price_poly (by omega) (by omega)

theorem fee_poly (L : ℕ) : fee L ≤ 5848*(L+1)^3 :=
  price_poly le_rfl (by omega)

theorem fee_rate : CVP.Parameters.HasRate (fun _ L => fee L) 0 :=
  CVP.Parameters.HasRate.poly 5848 3 (fun _ L => fee_poly L)

theorem frontier_le (fit : m*n+m ≤ L) : frontier L m n ≤ 260+37*L := by
  rw [frontier, free_eq, SafeStart.a]
  omega

theorem frontier_bits (fit : m*n+m ≤ L) : addressBits (frontier L m n) ≤ L+9 := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have := frontier_le fit
  have : L < 2^L := Nat.lt_two_pow_self
  omega

theorem write_width (fit : m*n+m ≤ L) : writeWidth (window L m n) ≤ workingWidth L := by
  have := frontier_bits fit
  change 2*(L+addressBits (max (frontier L m n) 0)+2)+1 ≤ 4*L+23
  rw [max_eq_left (Nat.zero_le _)]
  omega

theorem ticks_le (fit : m*n+m ≤ L) : ticks m n ≤ 34*L+31 := by
  rw [ticks_eq]
  omega

theorem address_bound (pc : ℕ) (fit : m*n+m ≤ L) :
    addressBits (max (frontier L m n) (pc+69)) ≤ max (L+9) (DenomRAM.addrLen (pc+69)) := by
  rw [DenomRAM.addrLen_eq]
  rcases le_total (frontier L m n) (pc+69) with h | h
  · rw [max_eq_right h]
    exact le_max_right ..
  · rw [max_eq_left h]
    exact (frontier_bits fit).trans (le_max_left ..)

theorem charge_le (pc : ℕ) (fit : m*n+m ≤ L) :
    (window L m n).unit (pc+69) * ticks m n ≤ feeAt pc L := by
  have addr := address_bound pc fit
  let A := addressBits (max (frontier L m n) (pc+69))
  change (1+3*A+(L+A+2+1)^2) * ticks m n ≤ _
  unfold feeAt priceBound
  apply Nat.mul_le_mul _ (ticks_le fit)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (by unfold A; omega) 2)

theorem writes_card (hp : 257 < p) : (writes p l).card = 2*l+15 := by
  let low := rg 20 4 ∪ (rg 210 8 ∪ ({219,220,256} : Finset ℕ))
  have mem (a : ℕ) : a ∈ low ↔
      (20 ≤ a ∧ a < 24) ∨ (210 ≤ a ∧ a < 218) ∨ a = 219 ∨ a = 220 ∨ a = 256 := by
    simp only [low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  have eq : writes p l = low ∪ rg p (2*l) := by
    ext a
    rw [mem_writes, Finset.mem_union, mem, mem_rg]
    omega
  have disj : Disjoint low (rg p (2*l)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem] at ha
    rw [mem_rg] at hb
    omega
  rw [eq, Finset.card_union_of_disjoint disj, show low.card = 15 by decide]
  simp [rg, Nat.add_comm]

theorem sparse_le (fit : m*n+m ≤ L) :
    (writes (free L m n) (m*n+m)).card *
      (addressBits (window L m n).hi + writeWidth (window L m n) + 1) ≤ extraSpace L := by
  rw [writes_card (free_high ..)]
  have := frontier_bits fit
  have width := write_width fit
  unfold workingWidth at width
  change _ * (addressBits (frontier L m n) + _ + 1) ≤ _
  exact Nat.mul_le_mul (by omega) (by omega)

namespace Placed

variable (h : Placed c B t P x z)
include h

theorem time : z.time ≤ x.time + feeAt x.pc (cvpBits B t).length :=
  h.exec.time.trans (Nat.add_le_add_left (charge_le x.pc (Wire.cvpBits_entry_count B t)) _)

theorem time_public (pc : x.pc = 192) : z.time ≤ x.time + fee (cvpBits B t).length := by
  simpa only [pc, fee_public] using h.time

theorem peak_at (hi : k ≤ ticks m n) (hy : y ∈ (run P k x).support) :
    y.peak ≤ max x.peak (space x.mem + extraSpace (cvpBits B t).length) := by
  have cap : ∀ a ∈ writes (free (cvpBits B t).length m n) (m*n+m),
      a ≤ (window (cvpBits B t).length m n).hi := by
    intro a ha
    have := free_high (cvpBits B t).length m n
    rw [mem_writes] at ha
    change a ≤ free (cvpBits B t).length m n + (m*n+m) + (m*n+m)
    omega
  exact (h.exec.sparse_peak cap hi hy).trans (max_le_max le_rfl
    (Nat.add_le_add_left (sparse_le (Wire.cvpBits_entry_count B t)) _))

/-- In particular, old words of arbitrary size need no charged allowance. -/
theorem words_at (hi : k ≤ ticks m n) (hy : y ∈ (run P k x).support) (a : ℕ) :
    y.mem a = x.mem a ∨ bits (y.mem a) ≤ workingWidth (cvpBits B t).length :=
  (h.exec.words hi hy a).imp_right (fun le => le.trans
    (write_width (Wire.cvpBits_entry_count B t)))

/-- Includes writes that happen to reproduce the old value. -/
theorem journal :
    ∃ es : List DenomRAM.Effect, es.length = ticks m n ∧ DenomRAM.Records P x es ∧
      ∀ e ∈ es, DenomRAM.Small (workingWidth (cvpBits B t).length) e := by
  obtain ⟨es, len, log, small⟩ := h.exec.records
  refine ⟨es, len, log, ?_⟩
  rintro (_ | ⟨a, v⟩) he
  · trivial
  · exact Nat.le_trans (small _ he) (write_width (Wire.cvpBits_entry_count B t))

theorem accesses (pc : x.pc = 192) :
    let L := (cvpBits B t).length
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P x (ticks m n) (260+37*L) (2*L+11) := by
  intro L
  have fit := Wire.cvpBits_entry_count B t
  apply (h.exec.span _ le_rfl).prefix.mono (frontier_le fit)
  have addr := address_bound x.pc fit
  rw [pc, show DenomRAM.addrLen (192+69) = 9 by decide, max_eq_left (by omega :
    9 ≤ (cvpBits B t).length+9)] at addr
  change L + addressBits (max (frontier L m n) (x.pc+69)) + 2 ≤ 2*L+11
  rw [pc]
  dsimp only [L]
  omega

end Placed

#print axioms workingWidth
#print axioms fee
#print axioms feeAt
#print axioms feeAt_poly
#print axioms fee_rate
#print axioms Placed.time
#print axioms Placed.peak_at
#print axioms Placed.journal
#print axioms Placed.accesses
end CVPRelease.ColumnRAM
