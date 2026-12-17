import ExactCVP.ReleasePublicCopyHigh

/-!
# Paying for the control word and restoring its public value

A failed guard writes 1 to 256. Once that address is part of the declared
output, all guards in this file and the remaining tail take the true branch.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

variable {w : Window} {p d : ℕ} {r : Fin 256} {m : Memory} {bs : List Bool}

/-- Register zero and the length remain available while the low index
decreases. The suffix now includes word 256 without any exception. -/
structure Pending (p : ℕ) (bs : List Bool) (j : ℕ) (m : Memory) : Prop
    extends Saved p bs m where
  copied : ∀ i, j < i → i ≤ bs.length → m i = loadBits bs i

theorem test_path (h : Layout w p bs.length) (saved : Saved p bs m)
    (lo : 2 ≤ r.val) (hi : r.val ≤ 4) (hd : d ≤ 256) :
    ∃ u, Path w p bs.length (writes bs.length) (block (testOps r d)) m u 2 ∧
      Saved p bs u ∧ u r.val = (bs.length : ℤ) - d ∧ ∀ a, a ≠ r.val → u a = m a := by
  have top := h.fits
  have hp := h.above
  have ne : 1 ≠ r.val := by omega
  have wd : addressBits d ≤ (w.env 0).width := address_word (by omega)
  have wl : addressBits bs.length ≤ (w.env 0).width := address_word (by omega)
  have ok : Checked w p bs.length (writes bs.length) (testOps r d) m := by
    simp [testOps, Checked, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Op.writeAddress, ReadOK, Register, mem_writes, Finsupp.update_apply,
      ne, saved.len, wd, wl, hi]
    omega
  have keep (a : ℕ) (ha : a ≠ r.val) : evalBlock (testOps r d) m a = m a := by
    simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ha]
  refine ⟨_, Path.ofBlock _ ok, saved.keep hp (fun a ha => keep a (by omega)), ?_, keep⟩
  simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ne, saved.len]

/-- An indirect store is required because the bank has no direct register 256. -/
theorem repair_block (h : Layout w p bs.length) (saved : Saved p bs m)
    (long : 256 ≤ bs.length) :
    ∃ u, Path w p bs.length (writes bs.length) (block repairOps) m u 4 ∧
      u 256 = loadBits bs 256 ∧ ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 256 → u a = m a := by
  have hp := h.above
  have hi := h.fits
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wc : bits (256 : ℤ) ≤ (w.env 0).width := address_word (i := 256) (by omega)
  have wa : bits ((p : ℤ) + 256) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := p+256) (by omega)
  have addr : ((p : ℤ) + 256).toNat = p+256 := by omega
  have word := h.loaded long
  have ok : Checked w p bs.length (writes bs.length) repairOps m := by
    simp [repairOps, Checked, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Op.writeAddress, ReadOK, Register, mem_writes, Finsupp.update_apply,
      saved.ptr, addr, saved.src _ long, wp, wa, wc, word]
    omega
  refine ⟨_, Path.ofBlock _ ok, ?_, ?_⟩
  · simp [repairOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, saved.ptr,
      addr, saved.src _ long]
  · intro a n2 n3 nc
    simp [repairOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, n2, n3, nc]

theorem repair_path (h : Layout w p bs.length) (done : HighDone p bs m) :
    ∃ u, Path w p bs.length (writes bs.length) repair m u (repairTicks bs.length) ∧
      Pending p bs 4 u := by
  obtain ⟨v, test, saved, guard, keep⟩ := test_path (r := r[2]) (d := 255)
    h done.toSaved (by decide) (by decide) (by decide)
  change v 2 = (bs.length : ℤ) - 255 at guard
  have word : bits (v 2) ≤ (w.env 0).width := by
    rw [guard]
    exact h.diff le_rfl (d := 255) (by decide)
  have top (a : ℕ) (ha : 4 < a) (hl : a ≤ bs.length) (ne : a ≠ 256) :
      v a = loadBits bs a :=
    (keep a (show a ≠ 2 by omega)).trans (done.copied a ha hl ne)
  unfold repairTicks
  split
  · rename_i long
    obtain ⟨u, body, cell, fr⟩ := repair_block h saved long
    have yes := Path.taken (r := r[2]) (show 0 < v 2 by omega) h.room
      (.inl (by decide)) word body
    refine ⟨u, test.join yes, saved.keep h.above ?_, ?_⟩
    · exact fun a ha => fr a (by omega) (by omega) (by omega)
    · intro a ha hl
      by_cases eq : a = 256
      · exact eq.symm ▸ cell
      · exact (fr a (by omega) (by omega) eq).trans (top a ha hl eq)
  · rename_i short
    have no := Path.skipped (r := r[2]) (a := block repairOps) (p := p) (L := bs.length)
      (show ¬0 < v 2 by omega) h.room (.inl (by decide)) word (control_mem bs.length)
    refine ⟨_, test.join no, saved.keep h.above ?_, ?_⟩
    · exact fun a ha => OutStream.transfer_keep _ (by omega)
    · intro a ha hl
      exact (OutStream.transfer_keep _ (by omega)).trans (top a ha hl (by omega))

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.test_path
#print axioms CVPRelease.PublicCopy.repair_path
