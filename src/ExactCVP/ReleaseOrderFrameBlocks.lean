import ExactCVP.ReleaseOrderFrameCode

/-! # Operand checks for the link and the two cursor updates -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval writeAddress instruction)
open Spill (Checked)

variable {W : Window} {F f : ℕ} {s : Memory}

theorem link_checked (lo : 265 ≤ F) (hi : F ≤ W.hi) (ptr : s 129 = (F : ℤ)) :
    ∃ u, Checked W linkOps s u {20,222,257} ∧ u 257 = (F : ℤ) ∧ u 222 = (F : ℤ) := by
  have a : bits 257 ≤ (W.env 0).width := address_word (i := 257) (by omega)
  have b : addressBits F ≤ (W.env 0).width := address_word hi
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [linkOps, baseReg, safeBlock, safeOp, lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, a, b]
    omega
  · simp [linkOps, baseReg, writesIn, lower, writeAddress, eval, Finsupp.update_apply]
  · simp [linkOps, baseReg, evalBlock, lower, eval, Finsupp.update_apply, ptr]

theorem recover_checked (lo : 265 ≤ F) (hi : F ≤ W.hi) (link : s 257 = (F : ℤ)) :
    ∃ u, Checked W recoverOps s u {20,222} ∧ u 222 = (F : ℤ) := by
  have a : bits 257 ≤ (W.env 0).width := address_word (i := 257) (by omega)
  have b : addressBits F ≤ (W.env 0).width := address_word hi
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [recoverOps, baseReg, safeBlock, safeOp, lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, link, a, b]
    omega
  · simp [recoverOps, baseReg, writesIn, lower, writeAddress]
  · simp [recoverOps, baseReg, evalBlock, lower, eval, Finsupp.update_apply, link]

theorem bump_checked (lo : 265 ≤ F) (hi : free F ≤ W.hi) (ptr : s 222 = (F : ℤ)) :
    ∃ u, Checked W bumpOps s u {20,129} ∧ u 129 = (free F : ℤ) := by
  unfold free at hi
  have a : bits 17 ≤ (W.env 0).width := address_word (i := 17) (by omega)
  have b : addressBits F ≤ (W.env 0).width := address_word (by omega)
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [bumpOps, baseReg, safeBlock, safeOp, lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, a, b]
    omega
  · simp [bumpOps, baseReg, writesIn, lower, writeAddress]
  · simp [bumpOps, baseReg, free, evalBlock, lower, eval, Finsupp.update_apply, ptr]

theorem forward_checked (q : Pass) (lo : 265 ≤ f) (hi : f ≤ W.hi) (ptr : s 173 = (f : ℤ)) :
    ∃ u, Checked W (forwardOps q) s u {20,(cursor q).val} ∧ u (cursor q).val = (f : ℤ) := by
  have b : addressBits f ≤ (W.env 0).width := address_word hi
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [forwardOps, safeBlock, safeOp, lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, b]
    omega
  · simp [forwardOps, writesIn, lower, writeAddress]
  · simp [forwardOps, evalBlock, lower, eval, Finsupp.update_apply, ptr]

#print axioms link_checked
#print axioms recover_checked
#print axioms bump_checked
#print axioms forward_checked

end CVPRelease.OrderFrame
