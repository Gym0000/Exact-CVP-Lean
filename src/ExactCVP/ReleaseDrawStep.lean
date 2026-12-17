import ExactCVP.ReleaseDrawCode
import ExactCVP.ReleaseDrawPack

/-! Local execution and width certificates for the two straight-line blocks. -/

namespace CVPRelease.Draw
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Pilot.B

/-- State just before the next loop test, after consuming the first i cells.
The temporary tag register is deliberately left unspecified. -/
structure Ready (s : Memory) (src : ℕ) (xs : List Bool) (i j : ℕ) : Prop where
  input : InputAt s src xs
  split : i + j = xs.length
  acc : s 20 = (pack (xs.take i) : ℤ)
  ptr : s 21 = ((src + i : ℕ) : ℤ)
  rem : s 22 = (j : ℤ)
  one : s 23 = 1

variable {w : Window} {src : ℕ} {xs : List Bool} {s : Memory} {i j : ℕ}

theorem Ready.transfer (h : Ready s src xs i j) (b : Bounds w src xs.length) :
    Ready (s.update ctl 1) src xs i j := by
  have fr := SameOutside.update_singleton s ctl 1
  exact ⟨h.input.frame b.separate (fr.mono (Finset.singleton_subset_iff.mpr ctrl_mem)),
    h.split, (fr 20 (by decide)).trans h.acc,
    (fr 21 (by decide)).trans h.ptr, (fr 22 (by decide)).trans h.rem,
    (fr 23 (by decide)).trans h.one⟩

theorem setup_ready (b : Bounds w src xs.length) (h : InputAt s src xs) :
    Ready (evalBlock setup s) src xs 0 xs.length := by
  refine ⟨h.frame b.separate (evalBlock_frame (setup_writes s)), Nat.zero_add _, ?_, ?_, ?_, ?_⟩
  all_goals simp [setup, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    h.base, h.len, pack]

theorem setup_safe (b : Bounds w src xs.length) (h : InputAt s src xs) :
    safeBlock w setup s := by
  have room := b.room
  have hend := b.end_le
  have hsrc : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have hlen : addressBits xs.length ≤ (w.env 0).width := address_word (by omega)
  have hz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have ho : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  simp [setup, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
    operands, Finsupp.update_apply, h.base, h.len, hz, ho, hsrc, hlen]
  omega

theorem tag_sub_one (x : Bool) : tag x - 1 = (x.toNat : ℤ) := by
  cases x <;> rfl

theorem Ready.cell (h : Ready s src xs i (j + 1)) (hi : i < xs.length) :
    s (src + i) = tag xs[i] := h.input.data ⟨i, hi⟩

private theorem cursor_nat (a b : ℕ) : ((a : ℤ) + b).toNat = a + b := by omega

theorem readBit_ready (b : Bounds w src xs.length) (h : Ready s src xs i (j + 1)) :
    Ready (evalBlock readBit s) src xs (i + 1) j := by
  have split := h.split
  have hi : i < xs.length := by omega
  refine ⟨h.input.frame b.separate (evalBlock_frame (readBit_writes s)), by omega,
    ?_, ?_, ?_, ?_⟩
  all_goals simp [readBit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    h.ptr, cursor_nat, h.cell hi, h.acc, h.rem, h.one, tag_sub_one, pack_take_succ hi]
  all_goals omega

/-- Both the previous accumulator and its double fit in the data word.
The upper bound on the double follows from the next prefix, even when its
low bit is zero. -/
theorem prefix_widths (b : Bounds w src xs.length) (hi : i < xs.length) :
    bits (pack (xs.take i) : ℤ) ≤ (w.env 0).width ∧
    bits ((pack (xs.take i) : ℤ) + pack (xs.take i)) ≤ (w.env 0).width := by
  have fits (k : ℕ) : bits (pack (xs.take k) : ℤ) ≤ (w.env 0).width :=
    (pack_bits _).trans ((List.length_take_le' k xs).trans b.wide)
  refine ⟨fits i, ?_⟩
  rw [← Nat.cast_add]
  apply le_trans _ (fits (i + 1))
  apply Nat.size_le_size
  rw [pack_take_succ hi]
  omega

theorem readBit_safe (b : Bounds w src xs.length) (h : Ready s src xs i (j + 1)) :
    safeBlock w readBit s := by
  have split := h.split
  have room := b.room
  have hend := b.end_le
  have hi : i < xs.length := by omega
  have hp : src + i < w.hi := by omega
  have ptr := address_word hp.le
  have rem : bits ((j + 1 : ℕ) : ℤ) ≤ (w.env 0).width := address_word (by omega)
  have ho : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have ht : bits (tag xs[i]) ≤ (w.env 0).width := by
    cases xs[i]
    · exact ho
    · exact address_word (by omega : 2 ≤ w.hi)
  have hd : bits (xs[i].toNat : ℤ) ≤ (w.env 0).width := by
    cases xs[i]
    · exact Nat.zero_le _
    · exact ho
  obtain ⟨ha, hdouble⟩ := prefix_widths b hi
  simp at ptr rem hd ha
  simp [readBit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, h.ptr, cursor_nat, h.cell hi, h.acc, h.one,
    h.rem, tag_sub_one]
  omega

end CVPRelease.Draw
