import ExactCVP.ReleasePublicCopyAccess

/-!
# Descending copy above register four

Only the signed guard can be negative, and only on a short input. Throughout
the loop the entire source remains intact. The copied interval temporarily
excludes the structured control word.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

variable {w : Window} {p j i L : ℕ} {m u : Memory} {bs : List Bool}

theorem Layout.diff (h : Layout w p L) (hi : i ≤ L) {d : ℕ} (hd : d ≤ 256) :
    bits ((i : ℤ) - d) ≤ (w.env 0).width := by
  have := h.fits
  have := h.above
  have bound : ((i : ℤ) - d).natAbs ≤ w.hi := by omega
  exact address_word bound

theorem Layout.loaded (h : Layout w p bs.length) (hi : i ≤ bs.length) :
    bits (loadBits bs i) ≤ (w.env 0).width := by
  cases i with
  | zero =>
    rw [loadBits_header]
    have := h.fits
    exact address_word (by omega)
  | succ j =>
    have hj : j < bs.length := hi
    rw [Nat.add_comm, loadBits_bit bs ⟨j, hj⟩]
    split
    · exact Writer.word_two w
    · exact Writer.word_one w

/-- The part of the input kept until the last two instructions that read it. -/
structure Saved (p : ℕ) (bs : List Bool) (m : Memory) : Prop where
  src : Slice p bs m
  ptr : m 0 = (p : ℤ)
  len : m 1 = (bs.length : ℤ)

theorem Saved.keep (h : Saved p bs m) (lo : 257 < p)
    (unchanged : ∀ a, a < 2 ∨ 256 < a → u a = m a) : Saved p bs u :=
  ⟨fun i hi => (unchanged _ (by omega)).trans (h.src i hi),
    (unchanged _ (by omega)).trans h.ptr, (unchanged _ (by omega)).trans h.len⟩

structure Cursor (p : ℕ) (bs : List Bool) (j : ℕ) (m : Memory) : Prop
    extends Saved p bs m where
  index : j ≤ bs.length
  guard : m 2 = (j : ℤ) - 4
  dest : m 3 = (j : ℤ)
  copied : ∀ i, 4 < i → j < i → i ≤ bs.length → i ≠ 256 → m i = loadBits bs i

structure HighDone (p : ℕ) (bs : List Bool) (m : Memory) : Prop
    extends Saved p bs m where
  copied : ∀ i, 4 < i → i ≤ bs.length → i ≠ 256 → m i = loadBits bs i

theorem start_path (h : Layout w p bs.length) (src : Slice p bs m) (ptr : m 204 = (p : ℤ)) :
    ∃ u, Path w p bs.length (writes bs.length) (block startOps) m u 6 ∧
      Cursor p bs bs.length u := by
  have lo := h.above
  have hi := h.fits
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wl : addressBits bs.length ≤ (w.env 0).width := address_word (by omega)
  have w4 : bits (4 : ℤ) ≤ (w.env 0).width := address_word (i := 4) (by omega)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have np : p ≠ 0 := by omega
  have n1 : p ≠ 1 := by omega
  have n2 : p ≠ 2 := by omega
  have ok : Checked w p bs.length (writes bs.length) startOps m := by
    simp [startOps, Checked, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Op.writeAddress, ReadOK, Register, mem_writes, Finsupp.update_apply,
      src.header, ptr, np, n1, n2, wp, wl, w4, w0]
    omega
  have path := Path.ofBlock startOps ok
  refine ⟨_, path, ⟨src.keep h path.frame, ?_, ?_⟩, le_rfl, ?_, ?_, ?_⟩
  · simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr]
  · simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, np, src.header]
  · simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, np, src.header]
  · simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, np, n1, n2,
      src.header]
  · intros
    omega

theorem round_path (h : Layout w p bs.length) (cur : Cursor p bs j m) (on : 4 < j) :
    ∃ u, Path w p bs.length (writes bs.length) (block highOps) m u 6 ∧
      Cursor p bs (j-1) (u.update ctl 1) := by
  have lo := h.above
  have hi := h.fits
  have hj := cur.index
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wj : addressBits j ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((p : ℤ) + j) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wg : bits ((j : ℤ) - 4) ≤ (w.env 0).width := h.diff hj (d := 4) (by decide)
  have data := cur.src j hj
  have word := h.loaded hj
  have addr : ((p : ℤ) + j).toNat = p+j := by omega
  have ne : p+j ≠ 4 := by omega
  have n2 : 2 ≠ j := by omega
  have n3 : 3 ≠ j := by omega
  have n4 : 4 ≠ j := by omega
  have ok : Checked w p bs.length (writes bs.length) highOps m := by
    simp [highOps, Checked, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Op.writeAddress, ReadOK, Register, mem_writes, Finsupp.update_apply,
      cur.ptr, cur.dest, cur.guard, addr, ne, n2, n3, data, word, wp, wj, wa, wg,
      Writer.word_one]
    omega
  have path := Path.ofBlock highOps ok
  let v := (evalBlock highOps m).update ctl 1
  have keep (a : ℕ) (ha : a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4 ∧ a ≠ j ∧ a ≠ 256) : v a = m a := by
    rw [OutStream.transfer_keep _ ha.2.2.2.2]
    simp [highOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur.dest,
      ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1]
  have fr : SameOutside (writes bs.length) m v := path.frame.update (control_mem _) 1
  refine ⟨_, path, ⟨cur.src.keep h fr, (keep 0 (by omega)).trans cur.ptr,
    (keep 1 (by omega)).trans cur.len⟩, by omega, ?_, ?_, ?_⟩
  · rw [OutStream.transfer_keep _ (by decide)]
    simp [highOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur.dest,
      cur.guard, n2]
    omega
  · rw [OutStream.transfer_keep _ (by decide)]
    simp [highOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur.dest, n3]
    omega
  · intro i h4 hji hi' ne'
    by_cases eq : i = j
    · subst i
      rw [OutStream.transfer_keep _ ne']
      simp [highOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur.dest,
        cur.ptr, addr, ne, data, Ne.symm n2, Ne.symm n3, Ne.symm n4]
    · exact (keep i (by omega)).trans (cur.copied i h4 (by omega) hi' ne')

/-- All back edges and the last failed test are included in the count. -/
theorem high_path (h : Layout w p bs.length) (cur : Cursor p bs j m) :
    ∃ u, Path w p bs.length (writes bs.length) high m u (9*(j-4)+3) ∧ HighDone p bs u := by
  generalize eq : j-4 = n
  induction n generalizing m j with
  | zero =>
    have word : bits (m 2) ≤ (w.env 0).width := by
      rw [cur.guard]
      exact h.diff cur.index (d := 4) (by decide)
    have off : ¬0 < m 2 := by have := cur.guard; omega
    refine ⟨_, Path.done (r := r[2]) (a := block highOps) off h.room (.inl (by decide))
      word (control_mem _), cur.toSaved.keep h.above ?_, ?_⟩
    · exact fun a ha => OutStream.transfer_keep _ (by omega)
    · intro i h4 hi ne
      exact (OutStream.transfer_keep _ ne).trans (cur.copied i h4 (by omega) hi ne)
  | succ n ih =>
    have word : bits (m 2) ≤ (w.env 0).width := by
      rw [cur.guard]
      exact h.diff cur.index (d := 4) (by decide)
    have on : 0 < m 2 := by have := cur.guard; omega
    obtain ⟨v, one, next⟩ := round_path h cur (by omega)
    obtain ⟨u, rest, done⟩ := ih next (by omega)
    rw [show 9*(n+1)+3 = 1+6+2+(9*n+3) by omega]
    exact ⟨u, Path.more (r := r[2]) on h.room (.inl (by decide)) word
      (control_mem _) one rest, done⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.start_path
#print axioms CVPRelease.PublicCopy.round_path
#print axioms CVPRelease.PublicCopy.high_path
