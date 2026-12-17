import ExactCVP.ReleaseIssuedCode

/-! # Operand widths and exact executions of the two straight-line blocks -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Memory bits addressBits)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ShortBits (cap)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main (Window)
open Edge (ExactRun)

variable {s : Memory} {W : Window} {p q l n : ℕ} {a : ℤ}

def saves : Finset ℕ := {12,14,15,16,17,217,228}
def pointers : Finset ℕ := {216,13,220}
def changes := saves ∪ pointers

theorem mem_changes {i : ℕ} : i ∈ changes ↔
    12 ≤ i ∧ i ≤ 17 ∨ i = 216 ∨ i = 217 ∨ i = 220 ∨ i = 228 := by
  simp only [changes, saves, pointers, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

structure Registers (p q n l : ℕ) (a : ℤ) (s : Memory) : Prop where
  wire : s 228 = (p : ℤ)
  len : s 14 = (l : ℤ)
  capacity : s 15 = (cap l : ℤ)
  one : s 217 = 1
  rank : s 12 = (n : ℤ)
  factor : s 16 = a
  matrix : s 17 = (q : ℤ)

structure Descriptors (p q n l : ℕ) (a : ℤ) (s : Memory) : Prop extends Registers p q n l a s where
  copy : s 216 = (out p l : ℤ)
  table : s 13 = (dst p l : ℤ)
  bank : s 220 = (frontier p l : ℤ)

theorem save_exact (hp : 258 ≤ p) (hq : q ≤ p) (hn : n ≤ l) (room : frontier p l ≤ W.hi)
    (wide : bits a ≤ W.width) (base : s 204 = (p : ℤ)) (header : s p = (l : ℤ))
    (rows : s 231 = (n : ℤ)) (factor : s 222 = a) (matrix : s 226 = (q : ℤ)) :
    ∃ t, ExactRun W (block saveOps) s t 7 saves ∧ Registers p q n l a t := by
  unfold frontier dst out at room
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wl : addressBits l ≤ (W.env 0).width := address_word (i := l) (by omega)
  have wa := data_word (w := W) wide
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W saveOps s := by
    simp [saveOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, base, header, rows, factor, matrix, wp, wq, wn, wl, wa]
    omega
  have written : writesIn saves saveOps s := by
    simp [saveOps, saves, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock saveOps safe written, ?_⟩
  constructor <;> simp [saveOps, evalBlock, lower, eval, Finsupp.update_apply, base, header,
    rows, factor, matrix, cap]

theorem address_exact (hp : 258 ≤ p) (room : frontier p l ≤ W.hi)
    (h : Registers p q n l a s) :
    ∃ t, ExactRun W (block addressOps) s t 5 pointers ∧ Descriptors p q n l a t := by
  unfold frontier dst out at room
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wl : addressBits l ≤ (W.env 0).width := address_word (i := l) (by omega)
  have wc : addressBits (cap l) ≤ (W.env 0).width := address_word (i := cap l) (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w1 : bits ((p : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have w2 : bits ((p : ℤ)+1+l) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Nat.cast_add]
    exact address_word (by omega)
  have w3 : bits ((p : ℤ)+1+l+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Nat.cast_add, ← Int.natCast_succ]
    exact address_word (by omega)
  have w4 : bits ((p : ℤ)+1+l+1+cap l) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Nat.cast_add, ← Int.natCast_succ, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W addressOps s := by
    simp [addressOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, h.wire, h.one, h.len, h.capacity, wp, wl, wc, w1, w2, w3, w4]
    omega
  have written : writesIn pointers addressOps s := by
    simp [addressOps, pointers, writesIn, lower, writeAddress]
  have path := ExactRun.ofBlock addressOps safe written
  refine ⟨_, path, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;>
    simp [addressOps, evalBlock, lower, eval, Finsupp.update_apply,
      h.wire, h.one, h.len, h.capacity, h.rank, h.factor, h.matrix, frontier, dst, out]

#print axioms save_exact
#print axioms address_exact

end CVPRelease.Issued
