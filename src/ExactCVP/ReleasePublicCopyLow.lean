import ExactCVP.ReleasePublicCopyRepair

/-!
# Overwriting the scratch registers with their own output words

The guard for index one is the length itself. Even an empty declared buffer
is supported. The last load uses address zero for both pointer and result.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

variable {w : Window} {p : ℕ} {r : Fin 256} {m : Memory} {bs : List Bool}

theorem slot_block (h : Layout w p bs.length) (saved : Saved p bs m)
    (lo : 1 ≤ r.val) (hi : r.val ≤ 4) (valid : r.val ≤ bs.length) :
    ∃ u, Path w p bs.length (writes bs.length) (block (slotOps r)) m u 3 ∧
      u r.val = loadBits bs r.val ∧ ∀ a, a ≠ r.val → u a = m a := by
  have hp := h.above
  have top := h.fits
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits r.val ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((p : ℤ) + r.val) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have ne : 0 ≠ r.val := by omega
  have addr : ((p : ℤ) + r.val).toNat = p+r.val := by omega
  have diff : p ≠ 0 := by omega
  have word := h.loaded valid
  have ok : Checked w p bs.length (writes bs.length) (slotOps r) m := by
    simp [slotOps, Checked, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Op.writeAddress, ReadOK, Register, mem_writes, Finsupp.update_apply,
      saved.ptr, ne, addr, diff, saved.src _ valid, hi, wp, wi, wa, word]
    omega
  refine ⟨_, Path.ofBlock _ ok, ?_, ?_⟩
  · simp [slotOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      saved.ptr, ne, addr, diff, saved.src _ valid]
  · intro a ha
    simp [slotOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ha]

/-- The length register may be lost in the last iteration. The saved pointer
and the newly enlarged suffix are sufficient for the final self-load. -/
theorem slot_path (h : Layout w p bs.length) (before : Pending p bs r.val m)
    (lo : 1 ≤ r.val) (hi : r.val ≤ 4)
    (guard : m r.val = (bs.length : ℤ) - ((r.val-1 : ℕ) : ℤ)) :
    ∃ u, Path w p bs.length (writes bs.length) (slot r) m u (slotTicks bs.length r.val) ∧
      u 0 = (p : ℤ) ∧ (1 < r.val → u 1 = (bs.length : ℤ)) ∧
      ∀ i, r.val ≤ i → i ≤ bs.length → u i = loadBits bs i := by
  have word : bits (m r.val) ≤ (w.env 0).width := by
    rw [guard]
    exact h.diff le_rfl (by omega)
  unfold slotTicks
  split
  · rename_i valid
    obtain ⟨u, body, cell, keep⟩ := slot_block h before.toSaved lo hi valid
    have on : 0 < m r.val := by omega
    refine ⟨u, Path.taken on h.room (.inl hi) word body, (keep 0 (by omega)).trans before.ptr,
      fun gt => (keep 1 (by omega)).trans before.len, ?_⟩
    intro i hri hi'
    rcases hri.eq_or_lt with eq | gt
    · exact eq ▸ cell
    · exact (keep i gt.ne').trans (before.copied i gt hi')
  · rename_i short
    have off : ¬0 < m r.val := by omega
    refine ⟨_, Path.skipped off h.room (.inl hi) word (control_mem bs.length),
      (OutStream.transfer_keep _ (by decide)).trans before.ptr,
      fun _ => (OutStream.transfer_keep _ (by decide)).trans before.len, ?_⟩
    intros
    omega

theorem guarded_path (h : Layout w p bs.length) (before : Pending p bs r.val m)
    (lo : 2 ≤ r.val) (hi : r.val ≤ 4) :
    ∃ u, Path w p bs.length (writes bs.length) (guarded r) m u (2 + slotTicks bs.length r.val) ∧
      Pending p bs (r.val-1) u := by
  obtain ⟨v, test, saved, guard, keep⟩ := test_path (d := r.val-1)
    h before.toSaved lo hi (by omega)
  have next : Pending p bs r.val v :=
    ⟨saved, fun i gt hi' => (keep i gt.ne').trans (before.copied i gt hi')⟩
  obtain ⟨u, one, ptr, len, copied⟩ := slot_path h next (by omega) hi guard
  exact ⟨u, test.join one, ⟨saved.src.keep h one.frame, ptr, len lo⟩,
    fun i gt hi' => copied i (by omega) hi'⟩

theorem last_path (h : Layout w p bs.length) (before : Pending p bs 1 m) :
    ∃ u, Path w p bs.length (writes bs.length) last m u (slotTicks bs.length 1 + 1) ∧
      ∀ i ≤ bs.length, u i = loadBits bs i := by
  have guard : m 1 = (bs.length : ℤ) - ((1-1 : ℕ) : ℤ) := by simp [before.len]
  obtain ⟨v, one, ptr, _, copied⟩ := slot_path (r := r[1]) h before (by decide) (by decide) guard
  have src := before.src.keep h one.frame
  have hi := h.fits
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wl : addressBits bs.length ≤ (w.env 0).width := address_word (by omega)
  have ok : safeOp w v (.load 0 0) := by
    simp [safeOp, Op.instruction, memoryAddresses, operands, ptr, src.header, wp, wl]
    omega
  have head : Path w p bs.length (writes bs.length) (.atom (.load r[0] r[0])) v
      (v.update 0 (v (v 0).toNat)) 1 :=
    Path.atom (.load r[0] r[0]) (by intro d; simp [Named.Op.lower]) ok
      (show 0 ∈ writes bs.length by simp [mem_writes]) (by
        change ReadOK p bs.length v (.load 0 0)
        simp [ReadOK, Register, ptr])
  refine ⟨_, one.join head, ?_⟩
  intro i hi'
  cases i with
  | zero => simp [ptr, src.header]
  | succ i =>
    rw [Finsupp.update_apply, ite_eq_right (Nat.succ_ne_zero _)]
    exact copied _ (Nat.succ_le_succ (Nat.zero_le _)) hi'

theorem low_path (h : Layout w p bs.length) (before : Pending p bs 4 m) :
    ∃ u, Path w p bs.length (writes bs.length) low m u (lowTicks bs.length) ∧
      ∀ i ≤ bs.length, u i = loadBits bs i := by
  obtain ⟨_, four, s3⟩ := guarded_path (r := r[4]) h before (by decide) (by decide)
  obtain ⟨_, three, s2⟩ := guarded_path (r := r[3]) h s3 (by decide) (by decide)
  obtain ⟨_, two, s1⟩ := guarded_path (r := r[2]) h s2 (by decide) (by decide)
  obtain ⟨u, bottom, out⟩ := last_path h s1
  exact ⟨u, four.join (three.join (two.join bottom)), out⟩

/-- The final frame and all intermediate access guarantees use the same path. -/
theorem copy_path (h : Layout w p bs.length) (ptr : m 204 = (p : ℤ)) (src : Slice p bs m) :
    ∃ u, Path w p bs.length (writes bs.length) copy m u (ticks bs.length) ∧
      (∀ i ≤ bs.length, u i = loadBits bs i) ∧ Spec.Stores u bs := by
  obtain ⟨_, start, cur⟩ := start_path h src ptr
  obtain ⟨_, loop, done⟩ := high_path h cur
  obtain ⟨_, fix, ready⟩ := repair_path h done
  obtain ⟨u, tail, words⟩ := low_path h ready
  exact ⟨u, start.join (loop.join (fix.join tail)), words, stores_of_words words⟩

/-- The returning part is a genuine library fragment. It leaves the high
buffer, and every word above it, unchanged. -/
theorem copy_runs (above : 257 < p) (sep : bs.length+1 ≤ p) (ptr : m 204 = (p : ℤ))
    (src : Spec.Stores (OutStream.bufferView p m) bs) :
    Runs (window p bs.length) copy m (ticks bs.length) (writes bs.length)
      (fun u => Spec.Stores u bs ∧ (∀ i ≤ bs.length, u i = m (p+i)) ∧
        ∀ a ≥ p, u a = m a) := by
  have h : Layout (window p bs.length) p bs.length := ⟨above, sep, le_rfl⟩
  have slice := slice_of_stores src
  obtain ⟨u, path, words, store⟩ := copy_path h ptr slice
  exact ⟨u, _, path.steps, le_rfl, ⟨store, fun i hi => (words i hi).trans (slice i hi).symm,
    fun a ha => path.frame a (h.outside ha)⟩, path.frame, path.writes⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.slot_path
#print axioms CVPRelease.PublicCopy.last_path
#print axioms CVPRelease.PublicCopy.copy_path
#print axioms CVPRelease.PublicCopy.copy_runs
