import ExactCVP.ReleaseWriterPrepare
import ExactCVP.ReleaseWriterCount
import ExactCVP.ReleaseWriterDigits

/-! # Assembling a canonical signed field with an exact cost and frame -/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {m : Memory} {z : ℤ} {p t q k : ℕ}

/-- The sign is strictly after the delimiter even when there are no digits. -/
private theorem ends_trace {b : Bool}
    (lo : 257 < p) (sep : p < t) (top : t < w.hi)
    (one : m 20 = 1) (flag : m 25 = tag b) (addr : m 27 = (t : ℤ))
    (cursor : m 201 = (p : ℤ)) :
    ∃ u, Trace w {201, p, t} (block endsOps) m u 3 ∧
      u p = tag false ∧ u t = tag b ∧ u 201 = ((t+1 : ℕ) : ℤ) := by
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wt : addressBits t ≤ (w.env 0).width := address_word top.le
  have p20 : 20 ≠ p := by omega
  have p25 : 25 ≠ p := by omega
  have p27 : 27 ≠ p := by omega
  have t20 : 20 ≠ t := by omega
  have t27 : 27 ≠ t := by omega
  refine ⟨_, block_trace endsOps ?_ ?_, ?_⟩
  · simp [endsOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, one, flag, addr, cursor, wp, wt, p20,
      p25, p27, t20, t27, word_one, word_tag]
    omega
  · simp [endsOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      cursor, addr, p27]
  · simp [endsOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one, flag,
      addr, cursor, p20, p25, p27, t20, t27, show p ≠ 201 by omega, show t ≠ 201 by omega,
      sep.ne, show tag false = 1 from rfl]

theorem field_length (z : ℤ) : (Signed.ofInt z).wire.length = 2 * bits z + 2 := by
  rw [Signed.wire_length, Signed.digits_length]
  rfl

private theorem assemble {u : Memory} (z : ℤ)
    (ones : Tagged u q (List.replicate z.natAbs.size true))
    (stop : u (q+z.natAbs.size) = tag false)
    (digits : Tagged u (q+z.natAbs.size+1) z.natAbs.bits.reverse)
    (flag : u (q+1+2*z.natAbs.size) = tag (decide (z < 0))) :
    Tagged u q (Signed.ofInt z).wire := by
  rw [Signed.wire, Signed.digits_length]
  apply tagged_append ones
  rw [List.length_replicate]
  apply tagged_cons stop
  apply tagged_append digits
  rw [List.length_reverse, Nat.size_eq_bits_len,
    show q+z.natAbs.size+1+z.natAbs.size = q+1+2*z.natAbs.size by omega]
  exact tagged_single flag

/-- Exact returning path for the fixed writer. The size used in this
statement is a mathematical index of the path. It is never supplied as
machine input. The frame uses the actual field length, including at zero. -/
theorem writer_trace
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + (Signed.ofInt z).wire.length ≤ w.hi)
    (word : bits z ≤ (w.env 0).width) :
    ∃ u, Trace w (writes q (Signed.ofInt z).wire.length) writer m u (ticks (bits z)) ∧
      Result m z q u := by
  let d := z.natAbs.size
  have len : (Signed.ofInt z).wire.length = 2*d+2 := field_length z
  have wide : d ≤ (w.env 0).width := word
  have room : ctl < w.hi := by change 256 < w.hi; omega
  obtain ⟨s, prep, one, two, work, saved, flag, ptr, cur⟩ :=
    prepare_trace room (by omega) word input cursor
  obtain ⟨a, count, ones, signAddr, delimiter⟩ := count_trace (n := z.natAbs) (t := q+1)
    lo (by change q + d ≤ w.hi; omega) (by change q+1+2*d ≤ w.hi; omega)
    wide one two work ptr cur
  have a20 : a 20 = 1 := (count.frame _ (by rw [mem_countWrites]; omega)).trans one
  have a25 : a 25 = tag (decide (z < 0)) :=
    (count.frame _ (by rw [mem_countWrites]; omega)).trans flag
  obtain ⟨b, ends, stop, sign, advance⟩ := ends_trace (w := w) (p := q+d) (t := q+1+2*d)
    (by omega) (by omega) (by omega) a20 a25 signAddr delimiter
  have keep (i : ℕ) (hi : i ≤ 27) (h23 : i ≠ 23) (h27 : i ≠ 27) : b i = s i := by
    apply (ends.frame i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
    exact count.frame i (by rw [mem_countWrites]; omega)
  have back : b 27 = ((q+d+1+d : ℕ) : ℤ) := by
    rw [ends.frame 27 (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [show q+d+1+d = q+1+2*d by omega]
    exact signAddr
  obtain ⟨u, digit, digits⟩ := digit_trace (n := z.natAbs) (p := q+d+1)
    (by omega) (by change q+d+1+d ≤ w.hi; omega) wide
    ((keep 20 (by decide) (by decide) (by decide)).trans one)
    ((keep 21 (by decide) (by decide) (by decide)).trans two)
    ((keep 24 (by decide) (by decide) (by decide)).trans saved) back
  let E := writes q (Signed.ofInt z).wire.length
  have hp : scratch ⊆ E := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hc : countWrites q d ⊆ E := count_subset le_rfl (by omega)
  have he : ({201, q+d, q+1+2*d} : Finset ℕ) ⊆ E := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes]
    omega
  have hd : digitWrites (q+d+1) d ⊆ E := digit_subset (by omega) (by omega)
  have path : Trace w E writer m u (ticks (bits z)) := by
    change Trace w E writer m u (ticks d)
    rw [show ticks d = 11 + ((7*d+3) + (3 + (8*d+3))) by unfold ticks; omega]
    exact (prep.mono hp).seq ((count.mono hc).seq ((ends.mono he).seq (digit.mono hd)))
  have unchanged (i : ℕ) (high : 27 < i) (ctrl : i ≠ 256)
      (outside : i < q+d+1 ∨ q+1+2*d ≤ i) : u i = b i := by
    apply digit.frame
    change i ∉ digitWrites (q+d+1) d
    rw [mem_digitWrites]
    omega
  have prefixOut : Tagged u q (List.replicate d true) := by
    apply tagged_congr ones
    intro i h1 h2
    rw [List.length_replicate] at h2
    change i < q+d at h2
    rw [unchanged i (by omega) (by omega) (by omega)]
    exact ends.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨src, regs⟩ := reg_frame lo path.frame
  refine ⟨u, path, assemble z prefixOut ?_ digits ?_, ?_, src.trans input, regs⟩
  · exact (unchanged (q+d) (by omega) (by omega) (by omega)).trans stop
  · exact (unchanged (q+1+2*d) (by omega) (by omega) (by omega)).trans sign
  · rw [unchanged 201 (by omega) (by omega) (by omega), advance, len,
      show q+1+2*d+1 = q+(2*d+2) by omega]

end CVPRelease.Writer

#print axioms CVPRelease.Writer.writer_trace
