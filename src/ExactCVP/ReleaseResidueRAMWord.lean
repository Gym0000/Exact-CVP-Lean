import ExactCVP.ReleaseNetTape
import ExactCVP.ReleasePickTicket
import ExactCVP.ReleaseTapeRAM

/-! The one-attempt word and its relationship to the movement sampler. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

/-- The dedicated block in the flat host tape, including the unused suffix. -/
abbrev Tape (n H : ℕ) := NetTape.Bits (Residue.budget n H 1)

theorem tape_length (n H : ℕ) : Residue.budget n H 1 = n * (H + 17) :=
  Nat.one_mul _

def width (n p : ℕ) := Nat.clog 2 (Nat.pow p n)

variable {n p H src : ℕ} {m : LinftySVP.Algorithm.Memory}

/-- The unpadded request at the actual modulus. -/
def sample (p : ℕ) (x : Tape n H) : Fin (width n p) → Bool :=
  Residue.prefixBits (width n p) x

def raw (p : ℕ) (x : Tape n H) := Weights.Pure.word (sample p x)

def selectWord (T t : ℕ) := if t < T then t else 0

def accepted (p : ℕ) (x : Tape n H) := selectWord (Nat.pow p n) (raw p x)

theorem width_eq (n : ℕ) (hp : 0 < p) : width n p = (p ^ n - 1).size :=
  (PickTicket.size_pred (pow_pos hp n)).symm

theorem width_le (n : ℕ) (small : p < 2 ^ (H+17)) : width n p ≤ n * (H+17) := by
  simpa only [width, Residue.bitCount, Nat.one_mul] using Residue.bitCount_le n 1 small

theorem pow_size (hp : 0 < p) (small : p < 2 ^ (H+17)) {i : ℕ} (hi : i ≤ n) :
    (p ^ i).size ≤ n * (H+17) + 1 := by
  apply Nat.size_le.mpr
  have h : p ^ i ≤ p ^ n := Nat.pow_le_pow_right hp hi
  refine lt_of_le_of_lt (h.trans (Nat.pow_le_pow_left small.le n)) ?_
  rw [← pow_mul, Nat.mul_comm (H+17)]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem raw_size (p : ℕ) (x : Tape n H) : (raw p x).size ≤ width n p := by
  rw [raw, Weights.Pure.word_eq]
  exact Nat.size_le.mpr (Weights.word_lt _)

theorem accepted_lt (hp : 0 < p) (x : Tape n H) : accepted p x < p ^ n := by
  unfold accepted selectWord
  split
  · assumption
  · exact pow_pos hp n

theorem sample_tagged (small : p < 2 ^ (H+17)) {x : Tape n H}
    (tags : Pilot.B.Tagged m src (List.ofFn x)) :
    Pilot.B.Tagged m src (List.ofFn (sample p x)) := by
  have h : width n p ≤ Residue.budget n H 1 := by
    rw [tape_length]
    exact width_le n small
  rw [sample, Residue.prefixBits_eq h]
  exact Draw.tagged_ofFn_iff.mpr fun i => Draw.tagged_ofFn_iff.mp tags (Fin.castLE h i)

/-- Even the exhaustion branch agrees coordinate by coordinate. -/
theorem padded_val (p : ℕ) (x : Tape n H) (i : Fin n) :
    (Residue.paddedDraw n p H 1 x i).val = accepted p x / p ^ i.val % p := by
  rw [Residue.paddedDraw, Residue.draw, Residue.accepted, Weights.Pure.firstAccepted]
  unfold accepted selectWord
  split
  · rename_i h
    rw [ite_eq_left (show raw p x < Nat.pow p n from h)]
    exact Residue.digits_val _ i
  · rename_i h
    rw [ite_eq_right (show ¬raw p x < Nat.pow p n from h)]
    rw [Weights.Pure.firstAccepted, Nat.zero_div]
    exact Residue.digit_val _ _

/-- Exact observations include the addresses as well as the two tag values. -/
def reads (src p : ℕ) (x : Tape n H) := PickTicket.tagReads src (List.ofFn (sample p x))

theorem reads_addresses (src p : ℕ) (x : Tape n H) :
    (reads src p x).map Prod.fst = List.range' src (width n p) := by
  rw [reads, PickTicket.tagReads_addresses, List.length_ofFn]

#print axioms width
#print axioms sample
#print axioms raw
#print axioms selectWord
#print axioms accepted
#print axioms reads
#print axioms padded_val

end CVPRelease.ResidueRAM
