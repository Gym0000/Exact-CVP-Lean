import ExactCVP.ReleaseWriterTrace

/-! # The unary pass

At the start of a recursive suffix the remaining magnitude is `n`, the next
prefix address is `p` and the prospective sign address is `t`. These two
addresses advance by one and two respectively. The frame of the suffix
excludes the bit just emitted by its caller.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open Pilot.B

variable {w : Window} {m : Memory} {p t n : ℕ}

def countWrites (p d : ℕ) : Finset ℕ := {23, 27, 201, 256} ∪ rg p d

theorem mem_countWrites {i p d : ℕ} :
    i ∈ countWrites p d ↔ i = 23 ∨ i = 27 ∨ i = 201 ∨ i = 256 ∨ p ≤ i ∧ i < p+d := by
  simp only [countWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_rg, or_assoc]

theorem count_subset {q len p d : ℕ} (lo : q ≤ p) (hi : p+d ≤ q+len) :
    countWrites p d ⊆ writes q len := by
  intro a ha
  rw [mem_countWrites] at ha
  rw [mem_writes]
  omega

private theorem count_round {b : Bool}
    (lo : 257 < p) (hp : p < w.hi) (ht : t+2 ≤ w.hi)
    (wide : (Nat.bit b n).size ≤ (w.env 0).width)
    (one : m 20 = 1) (two : m 21 = 2) (work : m 23 = (Nat.bit b n : ℤ))
    (endPtr : m 27 = (t : ℤ)) (cur : m 201 = (p : ℤ)) :
    ∃ u, Trace w (countWrites p 1) (block countOps) m u 4 ∧ u p = 2 ∧
      u 23 = (n : ℤ) ∧ u 27 = ((t+2 : ℕ) : ℤ) ∧ u 201 = ((p+1 : ℕ) : ℤ) := by
  have wp : addressBits p ≤ (w.env 0).width := address_word hp.le
  have wt : addressBits t ≤ (w.env 0).width := address_word (by omega)
  have wn : bits (m 23) ≤ (w.env 0).width := by rw [work]; exact wide
  have ne20 : 20 ≠ p := by omega
  have ne23 : 23 ≠ p := by omega
  have ne27 : 27 ≠ p := by omega
  have ne201 : 201 ≠ p := by omega
  refine ⟨_, block_trace countOps ?_ ?_, ?_⟩
  · simp [countOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, cur, endPtr, one, two, ne20, ne201,
      wp, wt, wn, word_one, word_two]
    omega
  · simp [countOps, writesIn, Named.Op.lower, Op.eval, Finsupp.update_apply, Op.writeAddress,
      mem_countWrites, cur]
  · simp [countOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur, endPtr,
      one, two, work, ne20, ne23, ne27, ne201, Ne.symm ne201, div_bit]

/-- The first pass has a precise, shrinking write interval. It never touches
the saved magnitude or the sign tag. -/
theorem count_trace
    (lo : 257 < p) (hp : p + n.size ≤ w.hi) (ht : t + 2*n.size ≤ w.hi)
    (wide : n.size ≤ (w.env 0).width)
    (one : m 20 = 1) (two : m 21 = 2) (work : m 23 = (n : ℤ))
    (endPtr : m 27 = (t : ℤ)) (cur : m 201 = (p : ℤ)) :
    ∃ u, Trace w (countWrites p n.size) countLoop m u (7*n.size+3) ∧
      Tagged u p (List.replicate n.size true) ∧
      u 27 = ((t+2*n.size : ℕ) : ℤ) ∧ u 201 = ((p+n.size : ℕ) : ℤ) := by
  induction n using Nat.binaryRec' generalizing m p t with
  | zero =>
    have off : ¬0 < m 23 := by omega
    have word : bits (m 23) ≤ (w.env 0).width := by rw [work]; exact wide
    have ctrl : ctl ∈ countWrites p 0 := by
      change 256 ∈ _
      simp [mem_countWrites]
    refine ⟨_, loop_done (r := r[23]) (body := block countOps)
      (by change 256 < w.hi; omega) ctrl off word, tagged_nil _ _, ?_⟩
    change (m.update 256 1) 27 = _ ∧ (m.update 256 1) 201 = _
    simp [Finsupp.update_apply, endPtr, cur]
  | bit b n valid ih =>
    have nz := Nat.bit_ne_zero_iff.mpr valid
    have sz := Nat.size_bit nz
    have on : 0 < m 23 := by omega
    have word : bits (m 23) ≤ (w.env 0).width := by rw [work]; exact wide
    obtain ⟨u, step, bit, half, next, cursor⟩ :=
      count_round lo (by omega) (by omega) wide one two work endPtr cur
    have u1 : u 20 = 1 := (step.frame _ (by rw [mem_countWrites]; omega)).trans one
    have u2 : u 21 = 2 := (step.frame _ (by rw [mem_countWrites]; omega)).trans two
    have ret (a : ℕ) (ha : a ≠ 256) : (u.update ctl 1) a = u a := by
      change (u.update 256 1) a = _
      simp [Finsupp.update_apply, ha]
    obtain ⟨v, tail, blockOut, sign, out⟩ := ih (m := u.update ctl 1) (p := p+1) (t := t+2)
      (by omega) (by omega) (by omega) (by omega)
      ((ret _ (by decide)).trans u1) ((ret _ (by decide)).trans u2)
      ((ret _ (by decide)).trans half) ((ret _ (by decide)).trans next)
      ((ret _ (by decide)).trans cursor)
    have first : countWrites p 1 ⊆ countWrites p (Nat.bit b n).size := by
      intro a ha
      rw [mem_countWrites] at ha ⊢
      omega
    have rest : countWrites (p+1) n.size ⊆ countWrites p (Nat.bit b n).size := by
      intro a ha
      rw [mem_countWrites] at ha ⊢
      omega
    have ctrl : ctl ∈ countWrites p (Nat.bit b n).size := by
      change 256 ∈ _
      simp [mem_countWrites]
    have path := loop_more (r := r[23]) (by change 256 < w.hi; omega) ctrl on word
      (step.mono first) (tail.mono rest)
    have head : v p = 2 := (tail.frame p (by rw [mem_countWrites]; omega)).trans
      ((ret _ (by omega)).trans bit)
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [show 7*(Nat.bit b n).size+3 = 1+4+2+(7*n.size+3) by omega]
      exact path
    · rw [sz, List.replicate_succ]
      exact tagged_cons head blockOut
    · rw [sign, show t+2+2*n.size = t+2*(Nat.bit b n).size by omega]
    · rw [out, show p+1+n.size = p+(Nat.bit b n).size by omega]

end CVPRelease.Writer
