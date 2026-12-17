import ExactCVP.ReleaseBacksolveTiny
import ExactCVP.ReleaseEdge

/-!
# A fixed mixed-radix digit writer

The immutable descriptor is (rank, ordinal, output base) in 210 through 212.
Register 220 is both the running denominator and the return register. The
loop maintains the next free output address in 23. Register 24 cycles through
1 and 2, so the radius in 22 doubles only after the second word of each pair.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open MixedRadix (codeBits)

/-- Initialize the unit, countdown, radius, pointer, multiplier, constant three
and denominator. The empty product is the correct return for rank zero. -/
def initOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨210, by decide⟩ ⟨20, by decide⟩,
   .const ⟨22, by decide⟩ 1,
   .mul ⟨23, by decide⟩ ⟨212, by decide⟩ ⟨20, by decide⟩,
   .const ⟨24, by decide⟩ 1,
   .const ⟨27, by decide⟩ 3,
   .const ⟨220, by decide⟩ 1]

/-- The new modulus is formed before touching the old denominator. -/
def radixOps : Ops :=
  [.add ⟨25, by decide⟩ ⟨22, by decide⟩ ⟨22, by decide⟩,
   .add ⟨25, by decide⟩ ⟨25, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨25, by decide⟩ ⟨25, by decide⟩ ⟨220, by decide⟩]

/-- Use the original ordinal on every pass. Subtract in the signed RAM. -/
def digitOps : Ops :=
  [.emod ⟨26, by decide⟩ ⟨211, by decide⟩ ⟨25, by decide⟩,
   .ediv ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨220, by decide⟩,
   .sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨22, by decide⟩]

def storeOps : Ops := [.store ⟨23, by decide⟩ ⟨26, by decide⟩]

/-- Commit the modulus, scale the radius, toggle the multiplier and
advance the pointer and countdown. -/
def advanceOps : Ops :=
  [.mul ⟨220, by decide⟩ ⟨25, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨24, by decide⟩,
   .sub ⟨24, by decide⟩ ⟨27, by decide⟩ ⟨24, by decide⟩,
   .add ⟨23, by decide⟩ ⟨23, by decide⟩ ⟨20, by decide⟩,
   .sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩]

def body : Text := .seq (.seq (block radixOps) (block digitOps))
  (.seq (block storeOps) (block advanceOps))

def text : Text := .seq (block initOps) (.whilePos ⟨21, by decide⟩ body)

def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 24 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 24 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

/-- Seven setup operations, three control instructions per pass and
three more for the final failed test and fall-through transfer. -/
def ticks (n : ℕ) := 7 + (n * (12 + 3) + 3)

theorem ticks_eq (n : ℕ) : ticks n = 15*n + 10 := by unfold ticks; omega

def fixed : Finset ℕ := rg 20 8 ∪ {220, 256}
def writes (out n : ℕ) := fixed ∪ rg out n

theorem mem_fixed {x : ℕ} :
    x ∈ fixed ↔ (20 ≤ x ∧ x < 28) ∨ x = 220 ∨ x = 256 := by
  simp only [fixed, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_writes {x out n : ℕ} :
    x ∈ writes out n ↔ ((20 ≤ x ∧ x < 28) ∨ x = 220 ∨ x = 256) ∨
      (out ≤ x ∧ x < out + n) := by
  simp only [writes, Finset.mem_union, mem_fixed, mem_rg]

/-- The output may occupy any interval avoiding the actual registers.
There is no condition on its contents, even for an interrupted earlier call. -/
def Separate (out n : ℕ) : Prop := Disjoint (rg out n) (fixed ∪ rg 210 3)

theorem separate_high {out n : ℕ} (high : 256 < out) : Separate out n := by
  apply Finset.disjoint_left.mpr
  intro x hx h
  rw [mem_rg] at hx
  rw [Finset.mem_union, mem_fixed, mem_rg] at h
  omega

theorem separate_empty (out : ℕ) : Separate out 0 := by
  simp [Separate, rg]

theorem writes_card {out n : ℕ} (h : Separate out n) : (writes out n).card = n + 10 := by
  have dis : Disjoint fixed (rg out n) :=
    (Disjoint.mono_right Finset.subset_union_left h).symm
  rw [writes, Finset.card_union_of_disjoint dis, show fixed.card = 10 by decide]
  simp [rg, Nat.add_comm]

/-- Only the three public registers are constrained at entry. -/
structure Args (out n a : ℕ) (m : Memory) : Prop where
  rank : m 210 = (n : ℤ)
  ordinal : m 211 = (a : ℤ)
  dest : m 212 = (out : ℤ)

/-- Payload width, allowing even a noncanonical ordinal of arbitrary size. -/
def width (n a : ℕ) := max (codeBits n) a.size

structure Layout (W : Window) (out n a : ℕ) : Prop where
  room : 256 < W.hi
  stop : out + n ≤ W.hi
  apart : Separate out n
  wide : width n a ≤ (W.env 0).width

variable {W : Window} {out n a : ℕ} {m u : Memory}

theorem Layout.rank (h : Layout W out n a) : n ≤ W.hi :=
  (Nat.le_add_left ..).trans h.stop

theorem Layout.slot (h : Layout W out n a) (i : Fin n) :
    out + i.val < W.hi ∧ out + i.val ∉ fixed := by
  have lt := Nat.add_lt_add_left i.isLt out
  have mem := mem_rg.mpr ⟨Nat.le_add_right out i.val, lt⟩
  exact ⟨lt.trans_le h.stop, fun hit =>
    Finset.disjoint_left.mp h.apart mem (Finset.mem_union_left _ hit)⟩

theorem Args.keep (h : Args out n a m) (sep : Separate out n)
    (fr : SameOutside (writes out n) m u) : Args out n a u := by
  have keep (x : ℕ) (hx : x ∈ rg 210 3) : u x = m x := by
    apply fr
    rw [writes, Finset.mem_union]
    have clean := Finset.disjoint_right.mp sep (Finset.mem_union_right fixed hx)
    rw [mem_rg] at hx
    exact not_or.mpr ⟨by rw [mem_fixed]; omega, clean⟩
  exact ⟨(keep 210 (by decide)).trans h.rank, (keep 211 (by decide)).trans h.ordinal,
    (keep 212 (by decide)).trans h.dest⟩

#print axioms text
#print axioms program
#print axioms ticks
#print axioms writes
#print axioms width
#print axioms writes_card

end CVPRelease.DigitRAM
