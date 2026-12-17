import ExactCVP.ReleaseGramRAMFetch

/-! # Machine multiplication, accumulation, division and store -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}
variable {a b : ℤ}

theorem accum_exact (room : 256 < W.hi) (inRegs : Fetched s k q a b)
    (acc : s 220 = l) (ha : ramBits a ≤ w) (hb : ramBits b ≤ w)
    (hl : ramBits l ≤ (W.env 0).width) (width : 2*w ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block accumOps) s u 2 dotWrites ∧ Counter u k ∧ u 220 = a*b+l := by
  have prod := product_bits ha hb
  have safe : safeBlock W accumOps s := by
    simp [accumOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, inRegs.pivot, inRegs.other, acc, hl]
    omega
  have writes : writesIn dotWrites accumOps s := by
    simp [accumOps, writesIn, Named.Op.lower, opWriteAddress, mem_dotWrites]
  refine ⟨_, ExactRun.ofBlock accumOps safe writes, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [accumOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      inRegs.one, inRegs.count, inRegs.pivot, inRegs.other, acc]

/-- The arithmetic block is framed at one cell. The machine uses signed
Euclidean division, including for nonmultiples of the denominator. -/
theorem store_exact (lo : 256 < r+k) (hi : r+k < W.hi) (inRegs : Fetched s k r a b)
    (denom : s 214 = d) (scale : s 215 = e) (acc : s 220 = l)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m) (hl : ramBits l ≤ dotWidth w m)
    (ha : ramBits a ≤ w) (hb : ramBits b ≤ w) (width : projectWidth w m ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block blendOps) s u 5 (insert (r+k) scratch) ∧ Counter u k ∧
      u (r+k) = blend d e l b a := by
  obtain ⟨left, right, diff, div⟩ := blend_bits d he hl hb ha
  unfold blend at div
  have addr : ramBits ((r : ℤ)+k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((r : ℤ)+k).toNat = r + k := by omega
  have wide := word_le_dot w m
  unfold projectWidth at width diff div
  have safe : safeBlock W blendOps s := by
    simp [blendOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, inRegs.pivot, inRegs.other, inRegs.addr,
      acc, scale, denom]
    omega
  have writes : writesIn (insert (r+k) scratch) blendOps s := by
    simp [blendOps, writesIn, Named.Op.lower, opWriteAddress, opEval,
      Finsupp.update_apply, inRegs.addr, eff, mem_scratch]
  have n20 : 20 ≠ r + k := by omega
  have n21 : 21 ≠ r + k := by omega
  refine ⟨_, ExactRun.ofBlock blendOps safe writes, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [blendOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, blend,
      inRegs.one, inRegs.count, inRegs.pivot, inRegs.other, inRegs.addr, acc, scale, denom,
      eff, n20, n21]

theorem handoff_exact (room : 256 < W.hi) (one : s 20 = 1) (value : s 220 = e)
    (he : ramBits e ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block handoffOps) s u 1 {215} ∧ u 215 = e := by
  have unit : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W handoffOps s := by
    simp [handoffOps, safeBlock, safeOp, Named.Op.lower, opInstruction, operands,
      memoryAddresses, one, value, he, unit]
    omega
  have writes : writesIn {215} handoffOps s := by
    simp [handoffOps, writesIn, Named.Op.lower, opWriteAddress]
  refine ⟨_, ExactRun.ofBlock handoffOps safe writes, ?_⟩
  simp [handoffOps, evalBlock, Named.Op.lower, opEval, one, value]

#print axioms store_exact

end CVPRelease.GramRAM
