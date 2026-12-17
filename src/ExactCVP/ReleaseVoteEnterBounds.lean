import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseHashBlock
import ExactCVP.ReleaseOutStream

/-!
# The fixed entry text and its resource bounds

The word bound for hashing depends on the height. Only the padded side
determines the widths of the serialized fields and the size of the wire.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Return immediately after the stream header has been stored. -/
def enter : Text := .seq HashBlock.program OutStream.stream

def code (pc : ℕ) : Program := fragment ctl (lowered enter) pc

theorem enter_coinFree : coinFree (lowered enter) = true :=
  coinFree_seq HashBlock.program_clean (OutStream.encoder_coinFree false)

theorem enter_size : (lowered enter).size = 119 := rfl

theorem code_length (pc : ℕ) : (code pc).length = 119 :=
  (fragment_length ..).trans enter_size

theorem code_eq (pc : ℕ) :
    code pc = HashBlock.code pc ++ OutStream.code OutStream.stream (pc+68) := by
  change fragment ctl (.seq (lowered HashBlock.program) (lowered OutStream.stream)) pc = _
  rw [fragment_seq, HashBlock.program_size]
  rfl

/-- Exclusive end of the wire reservation relative to the header address. -/
def capacity (P : ℕ) : ℕ :=
  OutStream.capacity false (OutStream.zwtCount P) (OutStream.zwtWidth P)

/-- Non-address operand allowance for both phases. -/
def width (h P : ℕ) : ℕ := HashBlock.width (WalkState.width h P)

/-- No addresses at or above the wire reservation's end are needed. -/
def window (h P p : ℕ) : Window := ⟨258, p + capacity P, width h P, by decide⟩

/-- Budget independent of the multiplier, cursor, payload and vote count. -/
def ticks (P : ℕ) : ℕ :=
  HashBlock.ticks P + OutStream.ticks false (OutStream.zwtCount P) (OutStream.zwtWidth P)

/-- Exact executed instruction count, including both loops' exit transfers. -/
def cost {P : ℕ} (q : Walk.Query P) : ℕ :=
  HashBlock.ticks P + OutStream.cost false (HashBlock.fields q)

/-- The three resident arrays in words, including both headers. -/
def storage (N P : ℕ) : ℕ := 3*N^2 + OutStream.zwtCount P + capacity P

variable {N P base dst p F h r k : ℕ} {x : Block N} {c : WalkState.State}
  {m u : Memory} {W : Window} {q : Walk.Query P}

theorem width_eq (h P : ℕ) : width h P = 11*h + 110*P.log2 + 166 := by
  rw [width, HashBlock.width, WalkState.width_log]
  omega

theorem side_width (h P : ℕ) : P.size ≤ WalkState.width h P := by
  have := WalkState.side_bits P
  rw [WalkState.width_log]
  omega

theorem stream_width (h P : ℕ) : OutStream.zwtWidth P ≤ width h P := by
  have := side_width h P
  unfold OutStream.zwtWidth width HashBlock.width
  omega

/-- All incoming numerical bounds for the generator. The shift register
holds the scale, and the signed test register holds the actual right hand side. -/
theorem input_widths (hp : 2 ≤ P) (fit : N ≤ P) (hx : Fits x h)
    (hr : r < P^10 * 2^(h+3)) (valid : c.Valid h) :
    HashBlock.Widths x P (2^(h+3)) r c.level c.goal (WalkState.rhs P c.index)
      (WalkState.width h P) := by
  have sizes := valid.sizes hp
  have side := side_width h P
  refine ⟨(Nat.size_le_size fit).trans side, side, WalkState.denom_bits h P,
    WalkState.multiplier_bits hr, valid.scale ▸ sizes.scale, sizes.goal, sizes.test, ?_⟩
  have le : 2^h ≤ 2^WalkState.width h P :=
    Nat.pow_le_pow_right (by decide) (by unfold WalkState.width; omega)
  intro i j
  obtain ⟨a,b,d⟩ := hx i j
  exact ⟨a.trans_le le, b.trans_le le, d.trans_le le⟩

theorem field_widths (legal : Walk.Valid q) :
    OutStream.Widths (HashBlock.fields q) (OutStream.zwtWidth P) :=
  OutStream.zwt_widths legal.2.1 legal.2.2.1 legal.2.2.2

theorem wire_fits (legal : Walk.Valid q) : 1 + (Signed.wire q).length ≤ capacity P := by
  have fit := (field_widths legal).fits false
  rw [HashBlock.fields_length] at fit
  exact fit

theorem cost_le (legal : Walk.Valid q) : cost q ≤ ticks P := by
  have bound := (field_widths legal).cost_le false
  rw [HashBlock.fields_length] at bound
  exact Nat.add_le_add_left bound _

theorem cost_eq (q : Walk.Query P) :
    2 * cost q = 2 * (23 + 46*P^2) + 22 + 22 * (1 + 3*P^2) + 15 * (Signed.wire q).length := by
  rw [cost, Nat.mul_add, HashBlock.ticks_eq, OutStream.cost_eq, HashBlock.fields_length]
  change 2 * (23 + 46*P^2) + (22 + 6*0 + 22*(1+3*(P*P)) + 15*(Signed.wire q).length) = _
  rw [pow_two]
  omega

theorem ticks_eq (P : ℕ) :
    ticks P = 34 + 46*P^2 + (1+3*P^2)*(26+165*P.size) := by
  rw [ticks, HashBlock.ticks_eq, OutStream.ticks, OutStream.zwtCount, OutStream.zwtWidth,
    show (OutStream.lead false).length = 0 from rfl, pow_two]
  ring

theorem capacity_eq (P : ℕ) :
    capacity P = (22*P.size+2)*(1+3*P^2)+1 := by
  rw [capacity, OutStream.capacity_stream, OutStream.zwtCount, OutStream.zwtWidth, pow_two]
  ring

private theorem square_bounds (hp : 2 ≤ P) :
    1 ≤ P^2 ∧ P^2 ≤ P^2*(1+P.log2) := by
  exact ⟨Nat.pow_pos (by omega), Nat.le_mul_of_pos_right _ (by omega)⟩

theorem ticks_le (hp : 2 ≤ P) : ticks P ≤ 844 * P^2 * (1+P.log2) := by
  obtain ⟨pos, le⟩ := square_bounds hp
  have size := WalkState.side_bits P
  rw [ticks_eq]
  calc
    _ ≤ 80*(P^2*(1+P.log2)) + 4*P^2*(191*(1+P.log2)) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring

theorem capacity_le (hp : 2 ≤ P) : capacity P ≤ 97 * P^2 * (1+P.log2) := by
  obtain ⟨pos, le⟩ := square_bounds hp
  have size := WalkState.side_bits P
  rw [capacity_eq]
  calc
    _ ≤ 24*(1+P.log2)*(4*P^2) + P^2*(1+P.log2) :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = _ := by ring

theorem storage_le (hp : 2 ≤ P) (fit : N ≤ P) :
    storage N P ≤ 104 * P^2 * (1+P.log2) := by
  have sq := Nat.pow_le_pow_left fit 2
  obtain ⟨pos, le⟩ := square_bounds hp
  have bound := capacity_le hp
  rw [Nat.mul_assoc] at bound
  rw [storage, OutStream.zwtCount, ← pow_two, Nat.mul_assoc 104]
  omega

end CVPRelease.VoteEnter
