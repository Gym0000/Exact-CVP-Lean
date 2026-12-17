import ExactCVP.ReleaseDenomRAMCode

/-! # Initializations and the shared physical addressing block -/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {W : Window} {m u : Memory} {s dst l w : ℕ} {q : Fin l → Pair}

/-- Only these three registers are live across loop iterations. -/
structure Live (m : Memory) (k d : ℕ) : Prop where
  one : m 20 = 1
  count : m 21 = (k : ℤ)
  acc : m 220 = (d : ℤ)

structure Pointers (m : Memory) (s k : ℕ) : Prop where
  num : m 22 = ((s + 2*k : ℕ) : ℤ)
  den : m 23 = ((s + 2*k + 1 : ℕ) : ℤ)

variable {k d : ℕ}

theorem Live.control (h : Live m k d) : Live (m.update ctl 1) k d := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one, h.count, h.acc]

theorem init_exact (lay : Layout W s dst l) (count : m 210 = (l : ℤ)) :
    ∃ u, ExactRun W (block initOps) m u 3 {20,21,220} ∧ Live u l 1 := by
  have room := lay.room
  have wl : addressBits l ≤ (W.env 0).width := address_word lay.count
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W initOps m := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, count, wl, one]
    omega
  have wr : writesIn {20,21,220} initOps m := by
    simp [initOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock initOps safe wr, ?_⟩
  constructor <;> simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count]

theorem reset_exact (lay : Layout W s dst l) (count : m 210 = (l : ℤ)) (live : Live m 0 d) :
    ∃ u, ExactRun W (block resetOps) m u 1 {21} ∧ Live u l d := by
  have room := lay.room
  have wl : addressBits l ≤ (W.env 0).width := address_word lay.count
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W resetOps m := by
    simp [resetOps, safeBlock, safeOp, Named.Op.lower, instruction,
      operands, memoryAddresses, count, live.one, wl, one]
    omega
  have wr : writesIn {21} resetOps m := by
    simp [resetOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock resetOps safe wr, ?_⟩
  constructor <;> simp [resetOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    count, live.one, live.acc]

/-- Both reads are inside the assigned input, even on the highest iteration. -/
theorem Layout.addresses (lay : Layout W s dst l) (i : Fin l) :
    257 < s+2*i.val ∧ s+2*i.val+1 < W.hi ∧
    257 < dst+i.val ∧ dst+i.val < W.hi := by
  have := lay.srcLow
  have := lay.dstLow
  have := lay.srcEnd
  have := lay.dstEnd
  omega

theorem addr_exact (i : Fin l) (lay : Layout W s dst l) (src : m 211 = (s : ℤ))
    (live : Live m (i.val+1) d) :
    ∃ u, ExactRun W (block addrOps) m u 4 {21,22,23} ∧
      Live u i.val d ∧ Pointers u s i.val := by
  obtain ⟨lo, hi, _⟩ := lay.addresses i
  have ws : addressBits s ≤ (W.env 0).width := address_word (i := s) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have twice : bits ((i.val : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have addr : bits ((s : ℤ) + (i.val + (i.val : ℤ))) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W addrOps m := by
    simp [addrOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, src, live.one, live.count,
      ws, wi, wc, twice, addr, one]
    omega
  have wr : writesIn {21,22,23} addrOps m := by
    simp [addrOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock addrOps safe wr, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [addrOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      src, live.one, live.count, live.acc, two_mul]

theorem addr_first : ({21,22,23} : Finset ℕ) ⊆ firstWrites := by decide

theorem addr_second : ({21,22,23} : Finset ℕ) ⊆ secondWrites dst l := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_second]
  omega

#print axioms init_exact
#print axioms reset_exact
#print axioms addr_exact

end CVPRelease.DenomRAM
