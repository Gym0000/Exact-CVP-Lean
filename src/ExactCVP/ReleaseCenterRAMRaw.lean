import ExactCVP.ReleaseCenterRAMSum

/-! # The physical unreduced fraction -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

/-- The actual arguments to normCore, in the bank it expects. -/
structure Raw (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ) (m : Memory) : Prop where
  num : m 20 = dotNum (dotDen a f) a f x
  den : m 21 = (dotDen a f : ℤ)

theorem subtract_run (b : Bounds W row vec a f x H Y) (c : Partial row vec a f x 0 m) :
    Runs W (block subtractOps) m 6 scanWrites (Raw a f x) := by
  have high := b.high
  have sep : ∀ {l : ℕ}, l ≤ 40 → row ≠ l := by intro l hl; omega
  have wr : writesIn scanWrites subtractOps m := by
    simp [subtractOps, writesIn, writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block subtractOps ?_ wr ⟨?_, ?_⟩
  · have room := b.room
    have lim := b.endRow
    have hp := address_word (w := W) (show row+1 ≤ W.hi by omega)
    have base := addrWord (W := W) (show row ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := b.one
    have den : addressBits a.den ≤ (W.env 0).width := b.offset.size.2.trans b.fieldWord
    have num : bits a.num ≤ (W.env 0).width := b.offset.size.1.trans b.fieldWord
    have d : addressBits (dotDen a f) ≤ (W.env 0).width := b.denWord
    have div := b.divWord a
    have off := b.clearWord b.offset
    have acc := b.sumWord 0
    simp at hp
    simp (disch := decide) [sep, subtractOps, safeBlock, safeOp, Named.Op.lower, instruction,
      eval, memoryAddresses, operands, Finsupp.update_apply, c.data.base, c.data.den, c.data.num,
      c.den, c.one, c.acc, clear_eq_mul]
    omega
  all_goals simp (disch := decide) [sep, subtractOps, evalBlock, Named.Op.lower, eval,
    Finsupp.update_apply, c.data.base, c.data.den, c.data.num, c.den, c.one, c.acc,
    clear_eq_mul, sum_end]

/-- Both passes together, prior to any gcd calculation. -/
theorem raw_run (b : Bounds W row vec a f x H Y) (h : Resident m row vec a f x) :
    Runs W rawText m (rawTicks n) scanWrites (Raw a f x) := by
  unfold rawTicks rawText
  apply (den_run b h).seq_same
  rintro _ _ ⟨c, d⟩
  exact (num_run b c d).seq_same fun _ _ p => subtract_run b p

theorem Raw.bounds (b : Bounds W row vec a f x H Y) (r : Raw a f x m) :
    bits (m 20) ≤ width n H Y ∧ bits (m 21) ≤ width n H Y ∧ 0 < m 21 := by
  rw [r.num, r.den]
  refine ⟨b.dot.numerator, b.dot.denominator.trans ?_, by exact_mod_cast dotDen_pos a f⟩
  unfold width dotGrowth
  omega

#print axioms raw_run
#print axioms Raw.bounds

end CVPRelease.CenterRAM

