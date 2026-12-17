import ExactCVP.ReleaseOrderFrameCompose

/-! # Physical readback and bounds in terms of the caller's own words -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spec (Coeff)

variable {F f g w n i : ℕ} {m b d t : Memory} {x y : Option (Coeff n)}

/-- Read a descriptor's value using its own tag and physical address. -/
def decode (n : ℕ) (m : Memory) (i : ℕ) : Option (Coeff n) :=
  if 0 < m i then some (Edge.rowView m (m (i+1)).toNat n) else none

/-- No pointer metadata from the two hash executions enters this observation. -/
def readPair (n : ℕ) (m : Memory) : Option (Coeff n) × Option (Coeff n) :=
  (decode n m (m 222).toNat, decode n m ((m 222).toNat+2))

theorem slot_decode {a : ScoreFold.Reply n} {W : Window} (h : ScoreFold.Slot W w t i a) :
    decode n t i = ScoreFold.value a := by
  cases a with
  | none => simp [decode, h.tag, ScoreFold.flag, ScoreFold.value]
  | some z =>
    obtain ⟨ptr, loc, _⟩ := h.payload z rfl
    have data : Edge.rowView t z.1 n = z.2 := funext loc.data
    simp [decode, h.tag, ScoreFold.flag, ptr, data, ScoreFold.value]

theorem Delivered.read (h : Delivered F g w m b d t x y) : readPair n t = (x,y) := by
  have stream := h.stream (W := window m g) (r := w) le_rfl le_rfl
  rw [readPair, h.addr, Int.toNat_natCast, slot_decode stream.head, slot_decode stream.tail.head,
    value_reply, value_reply]

theorem savedBits_le : savedBits m ≤ w ↔ ∀ i, Caller i → bits (m i) ≤ w := by
  rw [savedBits, Spill.width_le_iff]
  constructor
  · intro fit i member
    obtain ⟨r, hr, rfl⟩ := Spill.mem_registers.mp (caller_mem.mpr member)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    exact fit k hk
  · exact fun i k hk => i _ (caller_index k hk)

theorem Entry.size (h : Entry F m) : addressBits (free F) ≤ savedBits m + 1 := by
  have fbits := savedBits_le.mp (le_refl (savedBits m)) 129 (.inl ⟨by decide, by decide⟩)
  rw [h.ptr] at fbits
  have small : bits 17 ≤ bits (F : ℤ) := Nat.size_le_size (by have := h.high; omega : 17 ≤ F)
  have sum := LinftySVP.Algorithm.bits_add_bound _ _ fbits (small.trans fbits)
  have eq : (F : ℤ)+17 = (free F : ℤ) := by simp [free]
  rw [eq] at sum
  exact sum

theorem entry_fee (h : Entry F m) :
    fee 44 (savedBits m) (addressBits (free F)) ≤ fee 44 (savedBits m) (savedBits m+1) := by
  have := h.size
  rw [fee_eq, fee_eq]
  gcongr

/-- The price can also use any uniform bound on the original bank and
an upper bound on the final clean frontier. -/
theorem cover_fee (k : ℕ) (hi : f ≤ g) (wide : ∀ i, Caller i → bits (m i) ≤ w) :
    fee k (savedBits m) (addressBits f) ≤ fee k w (addressBits g) := by
  have := savedBits_le.mpr wide
  apply (fee_mono k _ hi).trans
  rw [fee_eq, fee_eq]
  gcongr

#print axioms slot_decode
#print axioms Delivered.read
#print axioms savedBits_le
#print axioms Entry.size
#print axioms entry_fee
#print axioms cover_fee

end CVPRelease.OrderFrame
