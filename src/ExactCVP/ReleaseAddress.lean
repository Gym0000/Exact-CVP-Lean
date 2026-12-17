import ExactCVP.ReleaseGuest
import ExactCVP.ReleaseAddressWriter

/-!
# Raw direct and indirect guest relocation

The entry points are `readDirect_returns`, `directDest_returns`,
`indirectDest_returns` and `indirectLoad_returns`. Their `Returns.exec`
field gives a pure run of the placed machine program. The physical read
variants do not require a guest image. Theorems `load_ready` and `store_ready`
prepare both operands and stop at the start of the supplied journal writer.
Use `Ready.enter` for that boundary or `Ready.complete` to include the writer.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose
open CVPRelease.Guest

variable {P : Program} {pc F a k c : ℕ} {m u g : Memory} {xs : List ℕ}
  {op : Instr} {v : ℤ}

/-- Appending a write extends the chronological journal by exactly one
occurrence, even for zero writes and repeated destinations. -/
theorem appendWrite_image (im : Image F g xs u) (a : ℕ) (v : ℤ) :
    Image F (g.update a v) (xs ++ [a]) (appendWrite F xs u a v) where
  values b := by
    simp only [appendWrite, Finsupp.update_apply, ite_eq_right (data_slot_ne F b xs.length),
      im.values]
    by_cases h : b = a
    · subst b
      simp
    · have ne : data F b ≠ data F a := by unfold data; omega
      simp [ne, h]
  journal j := by
    simp only [appendWrite, Finsupp.update_apply, ite_eq_right (data_slot_ne F a j).symm,
      im.journal]
    rcases lt_trichotomy j xs.length with h | h | h
    · have ne : slot F j ≠ slot F xs.length := by unfold slot; omega
      rw [ite_eq_right ne, List.getElem?_append_left h]
    · subst j
      simp
    · have ne : slot F j ≠ slot F xs.length := by unfold slot; omega
      rw [ite_eq_right ne, List.getElem?_eq_none (by omega : xs.length ≤ j),
        List.getElem?_eq_none (by simp; omega : (xs ++ [a]).length ≤ j)]
  covered b hb := by
    by_cases h : b = a
    · simp [h]
    · rw [Finsupp.update_apply, ite_eq_right h] at hb
      exact List.mem_append_left _ (im.covered b hb)

theorem writer_image (hf : 257 ≤ F) (im : Image F g xs u) (a : ℕ) (v : ℤ) :
    Image F (g.update a v) (xs ++ [a]) (writerMem F xs u a v) := by
  have old := appendWrite_image im a v
  have above (b : ℕ) (hb : F ≤ b) :
      writerMem F xs u a v b = appendWrite F xs u a v b := by
    rw [writerMem, Finsupp.update_apply, ite_eq_right (show b ≠ 221 by omega),
      Finsupp.update_apply, ite_eq_right (show b ≠ 225 by omega)]
  exact ⟨fun b => (above _ (by unfold data; omega)).trans (old.values b),
    fun j => (above _ (by unfold slot; omega)).trans (old.journal j), old.covered⟩

theorem writer_regs (hf : 257 ≤ F) (reg : Regs F xs.length u) (a : ℕ) (v : ℤ) :
    Regs F (xs ++ [a]).length (writerMem F xs u a v) := by
  have d : F ≤ data F a := by unfold data; omega
  have j : F ≤ slot F xs.length := by unfold slot; omega
  simp [Guest.Regs, writerMem, appendWrite, Finsupp.update_apply, reg.1, reg.2.2,
    show 220 ≠ data F a by omega, show 220 ≠ slot F xs.length by omega,
    show 222 ≠ data F a by omega, show 222 ≠ slot F xs.length by omega]

/-- All potentially written cells of the preparation and the writer. -/
def completeWrites (F n a : ℕ) : Finset ℕ :=
  {223, 224, 225, 226} ∪ {data F a, slot F n, 225, 221}

/-- The total cost of one journaled instruction is linear in the guest
charge and the widths of the base, host PC and journal count. -/
theorem Ready.totalCost_le (h : Ready P pc F g xs m op a v u k c) :
    c + writerCost F xs.length a v ≤ 329 + 10 * addressBits F + addressBits pc +
      6 * addressBits xs.length + 8 * instructionCost g op := by
  have payload : 2 * addressBits a + bits v ≤ 2 * instructionCost g op := by
    rcases h.operands with ⟨i, rfl, rfl⟩ | ⟨i, b, rfl, rfl, rfl⟩
    · change _ ≤ 2 * (1 + addressBits a + addressBits i + bits (g i) + bits (g (g i).toNat))
      omega
    · change _ ≤ 2 * (1 + addressBits i + addressBits b + bits (g i) + bits (g b))
      have := pointer_bits_bound (g i)
      omega
  have := writerCost_le F xs.length a v
  have := h.budget
  omega

/-- Exact execution through the end of the supplied writer. The charge
of the writer is separate, so the preparation estimate is independent
of the journal count. -/
theorem Ready.complete (h : Ready P pc F g xs m op a v u k c) (hf : 257 ≤ F)
    (s : State) (hp : s.pc = pc) (hm : s.mem = m) (live : s.halted = false) :
    ∃ z : State, run P (k + 6) s = PMF.pure z ∧ z.pc = pc + 16 ∧ z.halted = false ∧
      z.mem = writerMem F xs u a v ∧ z.time = s.time + c + writerCost F xs.length a v ∧
      Regs F (xs ++ [a]).length z.mem ∧ Image F (g.update a v) (xs ++ [a]) z.mem ∧
      Frame F s.mem z.mem ∧ SameOutside (completeWrites F xs.length a) s.mem z.mem ∧
      WritePrefix P s (k + 6) (completeWrites F xs.length a) := by
  obtain ⟨t, path, pt, lt, mt, ct, wt⟩ := h.path.exec s hp hm live
  obtain ⟨placement, pre, same, _⟩ := h.writer_runs hf
  obtain ⟨w, safe⟩ := writer_safe u
  have atPC : At P t.pc (fragment ctl (lowered (block writerOps)) t.pc) := by
    rw [pt]
    exact placement
  obtain ⟨z, mz, pz, lz, span⟩ := Steps.block writerOps safe t mt
  have tail := (span P lt atPC _ le_rfl).run
  have elapsed := block_time writerOps (by rw [mt]; exact safe : safeBlock w writerOps t.mem)
    lt atPC tail
  rw [mt, ct, writer_charge hf h.regs h.dest h.value] at elapsed
  have out := (writer_eval hf h.regs h.dest h.value).2
  rw [out] at mz
  have fr : SameOutside (completeWrites F xs.length a) s.mem z.mem := by
    rw [hm, mz]
    exact h.path.outside.union_trans same
  refine ⟨z, ?_, ?_, lz lt, mz, elapsed, ?_, ?_, ?_, fr, ?_⟩
  · rw [run_add, path, PMF.pure_bind]
    exact tail
  · rw [pz, pt]
    rfl
  · rw [mz]
    exact writer_regs hf h.regs a v
  · rw [mz]
    exact writer_image hf h.image a v
  · intro b hb caller
    apply fr
    simp [completeWrites, data, slot]
    omega
  · exact writePrefix_append path (writePrefix_mono wt Finset.subset_union_left)
      (writePrefix_mono (pre P t mt lt atPC) Finset.subset_union_right)

end CVPRelease.Address
