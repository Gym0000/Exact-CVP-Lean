import ExactCVP.ReleaseQueryRAMSelect

/-! # Writing one consecutive numerator and denominator pair -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

def localWrites : Finset ℕ := insert 237 temps
def pairWrites (a : ℕ) := insert a (insert (a+1) localWrites)

theorem mem_pairWrites {a b : ℕ} : b ∈ pairWrites a ↔
    b = a ∨ b = a+1 ∨ b = 237 ∨ (20 ≤ b ∧ b < 200) ∨ b = 256 := by
  simp only [pairWrites, localWrites, Finset.mem_insert, mem_temps]

theorem pair_sub (i : Fin (m*n)) : pairWrites (slot r i.val) ⊆ writes r m n := by
  intro a ha
  rw [mem_pairWrites, slot] at ha
  rw [mem_writes, count]
  omega

theorem local_sub (a : ℕ) : localWrites ⊆ pairWrites a :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)

theorem temps_pair (a : ℕ) : temps ⊆ pairWrites a :=
  fun _ h => local_sub a (Finset.mem_insert_of_mem h)

theorem put_exact {b a : ℕ} (addr : b+k+k = a) (lo : 256 < a) (hi : a+1 < W.hi)
    (one : s 236 = 1) (index : s 237 = (k : ℤ)) (base : s 238 = (b : ℤ))
    (num : bits (s 20) ≤ (W.env 0).width) (den : bits (s 21) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block putOps) s u 5 (pairWrites a) ∧
      u a = s 20 ∧ u (a+1) = s 21 ∧ u 237 = s 237 := by
  have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wb : addressBits b ≤ (W.env 0).width := address_word (i := b) (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (i := k) (by omega)
  have wd : bits ((k : ℤ)+k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wa' : bits ((a : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hi.le
  have eq : (b : ℤ)+((k : ℤ)+k) = (a : ℤ) := by omega
  have next : ((a : ℤ)+1).toNat = a+1 := by omega
  have d24 : 24 ≠ a := by omega
  have d21 : 21 ≠ a := by omega
  have safe : safeBlock W putOps s := by
    simp [putOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, one, index, base, eq, next, d24, d21, wb, wk, wd, wa, wa', num, den]
    omega
  have written : writesIn (pairWrites a) putOps s := by
    simp [putOps, writesIn, lower, writeAddress, eval, Finsupp.update_apply, one, index, base,
      eq, next, d24, mem_pairWrites]
  have d237 : 237 ≠ a := by omega
  have e237 : 237 ≠ a+1 := by omega
  refine ⟨_, ExactRun.ofBlock putOps safe written, ?_, ?_, ?_⟩ <;>
    simp [putOps, evalBlock, lower, eval, Finsupp.update_apply, one, index, base,
      eq, next, d24, d21, d237, e237]

#print axioms put_exact

end CVPRelease.QueryRAM
