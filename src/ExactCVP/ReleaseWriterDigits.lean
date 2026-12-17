import ExactCVP.ReleaseWriterTrace

/-! # Writing the most significant digit first in memory

The loop visits addresses in decreasing order. When the current magnitude
is `Nat.bit b n`, its low bit `b` belongs at offset `n.size`. The recursive
call is confined to the preceding `n.size` words.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open Pilot.B

variable {w : Window} {m : Memory} {p n : ℕ}

def digitWrites (p d : ℕ) : Finset ℕ := {24, 26, 27, 256} ∪ rg p d

theorem mem_digitWrites {i p d : ℕ} :
    i ∈ digitWrites p d ↔ i = 24 ∨ i = 26 ∨ i = 27 ∨ i = 256 ∨ p ≤ i ∧ i < p+d := by
  simp only [digitWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_rg, or_assoc]

theorem digit_subset {q len p d : ℕ} (lo : q ≤ p) (hi : p+d ≤ q+len) :
    digitWrites p d ⊆ writes q len := by
  intro a ha
  rw [mem_digitWrites] at ha
  rw [mem_writes]
  omega

private theorem digit_round {b : Bool}
    (lo : 257 < p) (hp : p < w.hi)
    (wide : (Nat.bit b n).size ≤ (w.env 0).width)
    (one : m 20 = 1) (two : m 21 = 2) (work : m 24 = (Nat.bit b n : ℤ))
    (ptr : m 27 = ((p+1 : ℕ) : ℤ)) :
    ∃ u, Trace w (digitWrites p 1) (block digitOps) m u 5 ∧
      u p = tag b ∧ u 24 = (n : ℤ) ∧ u 27 = (p : ℤ) := by
  have wp : addressBits p ≤ (w.env 0).width := address_word hp.le
  have ptrWord : bits (m 27) ≤ (w.env 0).width := by rw [ptr]; exact address_word hp
  have sub : m 27 - 1 = (p : ℤ) := by omega
  have wn : bits (m 24) ≤ (w.env 0).width := by rw [work]; exact wide
  have rem : bits (m 24 % 2) ≤ (w.env 0).width := by
    rcases (show m 24 % 2 = 0 ∨ m 24 % 2 = 1 by omega) with h | h
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact word_one w
  have bit : m 24 % 2 + 1 = tag b := by rw [work, mod_bit]
  have half : m 24 / 2 = (n : ℤ) := by rw [work, div_bit]
  refine ⟨_, block_trace digitOps ?_ ?_, ?_⟩
  · simp [digitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, one, two, sub, bit, wp, ptrWord, wn,
      rem, word_one, word_two, word_tag]
    omega
  · simp [digitOps, writesIn, Named.Op.lower, Op.eval, Finsupp.update_apply, Op.writeAddress,
      mem_digitWrites, one, sub]
  · simp [digitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one, two,
      sub, bit, half, show 24 ≠ p by omega, show 27 ≠ p by omega]

/-- Write precisely the reversed little-endian bit list, leaving the public
cursor, prefix, delimiter and sign outside every write of this pass. -/
theorem digit_trace
    (lo : 257 < p) (hp : p + n.size ≤ w.hi)
    (wide : n.size ≤ (w.env 0).width)
    (one : m 20 = 1) (two : m 21 = 2) (work : m 24 = (n : ℤ))
    (ptr : m 27 = ((p+n.size : ℕ) : ℤ)) :
    ∃ u, Trace w (digitWrites p n.size) digitLoop m u (8*n.size+3) ∧
      Tagged u p n.bits.reverse := by
  induction n using Nat.binaryRec' generalizing m with
  | zero =>
    have off : ¬0 < m 24 := by omega
    have word : bits (m 24) ≤ (w.env 0).width := by rw [work]; exact wide
    have ctrl : ctl ∈ digitWrites p 0 := by
      change 256 ∈ _
      simp [mem_digitWrites]
    refine ⟨_, loop_done (r := r[24]) (body := block digitOps)
      (by change 256 < w.hi; omega) ctrl off word, ?_⟩
    rw [Nat.zero_bits, List.reverse_nil]
    exact tagged_nil _ _
  | bit b n valid ih =>
    have nz := Nat.bit_ne_zero_iff.mpr valid
    have sz := Nat.size_bit nz
    have on : 0 < m 24 := by omega
    have word : bits (m 24) ≤ (w.env 0).width := by rw [work]; exact wide
    obtain ⟨u, step, bit, half, next⟩ := digit_round (p := p+n.size)
      (by omega) (by omega) wide one two work (by omega)
    have u1 : u 20 = 1 := (step.frame _ (by rw [mem_digitWrites]; omega)).trans one
    have u2 : u 21 = 2 := (step.frame _ (by rw [mem_digitWrites]; omega)).trans two
    have ret (a : ℕ) (ha : a ≠ 256) : (u.update ctl 1) a = u a := by
      change (u.update 256 1) a = _
      simp [Finsupp.update_apply, ha]
    obtain ⟨v, tail, digits⟩ := ih (m := u.update ctl 1) (by omega) (by omega)
      ((ret _ (by decide)).trans u1) ((ret _ (by decide)).trans u2)
      ((ret _ (by decide)).trans half) ((ret _ (by decide)).trans next)
    have first : digitWrites (p+n.size) 1 ⊆ digitWrites p (Nat.bit b n).size := by
      intro a ha
      rw [mem_digitWrites] at ha ⊢
      omega
    have rest : digitWrites p n.size ⊆ digitWrites p (Nat.bit b n).size := by
      intro a ha
      rw [mem_digitWrites] at ha ⊢
      omega
    have ctrl : ctl ∈ digitWrites p (Nat.bit b n).size := by
      change 256 ∈ _
      simp [mem_digitWrites]
    have path := loop_more (r := r[24]) (by change 256 < w.hi; omega) ctrl on word
      (step.mono first) (tail.mono rest)
    have last : v (p+n.size) = tag b :=
      (tail.frame _ (by rw [mem_digitWrites]; omega)).trans ((ret _ (by omega)).trans bit)
    refine ⟨v, ?_, ?_⟩
    · rw [show 8*(Nat.bit b n).size+3 = 1+5+2+(8*n.size+3) by omega]
      exact path
    · rw [Nat.bits_append_bit _ _ valid, List.reverse_cons]
      apply tagged_append digits
      rw [List.length_reverse, Nat.size_eq_bits_len]
      exact tagged_single last

end CVPRelease.Writer
