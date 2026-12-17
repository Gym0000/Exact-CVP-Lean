import ExactCVP.ReleaseOrderFrameBlocks

/-!
# The live reservation across calls

A stack is tied to the original memory. The other low words of an order
exit can be unrelated to its entry, including the old base register 222.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spill (Checked)
open Spec (Coeff)

structure Entry (F : ℕ) (m : Memory) : Prop where
  high : 265 ≤ F
  ptr : m 129 = (F : ℤ)
  clean : Guest.Clean F m

/-- The frame includes the original high prefix and leaves both descriptors open. -/
structure Stack (F : ℕ) (m s : Memory) : Prop where
  high : 265 ≤ F
  origin : m 129 = (F : ℤ)
  link : s 257 = (F : ℤ)
  saved : ∀ i (hi : i < caller.length), s (F+4+i) = m caller[i].val
  prior : ∀ j, 265 ≤ j → j < F → s j = m j

/-- Entry to an orientation. The new break replaces only 129 in the bank. -/
structure Ready (F p : ℕ) (m s : Memory) : Prop extends Stack F m s where
  room : free F ≤ p
  ptr : s 129 = (p : ℤ)
  bank : ∀ i, Caller i → i ≠ 129 → s i = m i
  clean : Guest.Clean p s

/-- Memory interface of one completed order, with its actual returned frontier.
No preservation of the argument registers or of other scratch is required. -/
structure Completed (p f w : ℕ) (a b : Memory) {n : ℕ} (x : Option (Coeff n)) : Prop where
  link : b 257 = a 257
  prior : ∀ j, 265 ≤ j → j < p → b j = a j
  frontier : b 173 = (f : ℤ)
  growth : p ≤ f
  clean : Guest.Clean f b
  row : GroupEngine.OutputRow n w f b x

variable {F p f n w j : ℕ} {m s a b : Memory} {x : Option (Coeff n)}

theorem Stack.words (h : Stack F m s) :
    WordsAt s (F+4) (Spill.snapshot caller m) := Spill.saved_iff.mp h.saved

theorem Stack.break_cell (h : Stack F m s) : s (F+13) = (F : ℤ) :=
  (h.saved 9 (by decide)).trans h.origin

theorem Stack.quota_cell (h : Stack F m s) : s (F+16) = m 212 := h.saved 12 (by decide)

theorem Ready.quota (h : Ready F p m s) : s 212 = m 212 :=
  h.bank _ (.inr rfl) (by decide)

theorem Stack.keep (h : Stack F m a) (link : b 257 = a 257)
    (kept : ∀ j, 265 ≤ j → j < free F → (j < F ∨ F+4 ≤ j) → b j = a j) :
    Stack F m b := by
  have := h.high
  refine ⟨h.high, h.origin, link.trans h.link, ?_, fun j lo hi =>
    (kept j lo (by unfold free; omega) (.inl hi)).trans (h.prior j lo hi)⟩
  intro i hi
  rw [caller_length] at hi
  exact (kept _ (by omega) (by unfold free; omega) (.inr (by omega))).trans
    (h.saved i (by rw [caller_length]; exact hi))

theorem Completed.stack (h : Completed p f w a b x) (r : Ready F p m a) : Stack F m b :=
  r.toStack.keep h.link (fun j lo hi _ => h.prior j lo (hi.trans_le r.room))

theorem Completed.read (h : Completed p f w a b x) : GroupEngine.read n b = x := by
  cases x with
  | none => simp [GroupEngine.read, h.row.1]
  | some x =>
    obtain ⟨flag, d, ptr, _, _, data, _⟩ := h.row
    have row : Edge.rowView b d n = x := funext data
    simp [GroupEngine.read, flag, ptr, row]

/-- Use an actual group exit at the caller's entry frontier. The link is
a separate obligation because the group interface only frames high cells. -/
theorem of_output {k pc : ℕ} {D : GroupGate.Data k n} {B : GroupEngine.Budget}
    {v z : State} (h : GroupEngine.Output D v pc B x z)
    (link : z.mem 257 = v.mem 257) :
    ∃ f, Completed D.p f B.width v.mem z.mem x ∧ f ≤ D.p+B.growth := by
  obtain ⟨f, port, grow, cap, clean, row⟩ := h.row
  exact ⟨f, ⟨link, h.prior, port, grow, clean, row⟩, cap⟩

theorem caller_index (i : ℕ) (hi : i < caller.length) : Caller caller[i].val :=
  caller_mem.mp (Spill.mem_registers.mpr ⟨_, List.getElem_mem hi, rfl⟩)

theorem caller_bits (m : Memory) (f : ℕ) (i : ℕ) (hi : i < caller.length) :
    bits (m caller[i].val) ≤ (window m f).width :=
  (Spill.fits_width .save 0 caller m i hi).trans (Nat.le_add_right (savedBits m) _)

theorem start_checked (h : Entry F m) :
    ∃ u, Checked (window m (free F)) startOps m u (startWrites F) ∧
      Ready F (free F) m u ∧ (∀ i < 4, u (F+i) = 0) := by
  let W := window m (free F)
  have lo := h.high
  obtain ⟨a, link, stored, base⟩ := link_checked (W := W) lo (Nat.le_add_right ..) h.ptr
  have low (i : ℕ) (hi : i < caller.length) : a caller[i].val = m caller[i].val := by
    have bound := caller_index i hi
    unfold Caller at bound
    apply link.frame
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have fit : Spill.Fits .save (F+4) caller a W.width := by
    intro i hi
    rw [Spill.src, low i hi]
    exact caller_bits ..
  obtain ⟨b, save, cells⟩ := Spill.checked_from (h := baseReg) (p := F) (k := 4)
    (W := W) caller_valid (by omega) base le_rfl fit
  have unchanged (j : ℕ) (hj : j < 265) (ne : j ≠ 20) : b j = a j := by
    apply save.frame
    rw [Spill.mem_save, show (Spill.scratch baseReg).val = 20 from rfl]
    omega
  obtain ⟨u, bump, port⟩ := bump_checked (W := W) lo le_rfl
    ((unchanged 222 (by decide) (by decide)).trans base)
  have full : Checked W startOps m u (startWrites F) := by
    refine (link.enlarge ?_).append ((save.enlarge ?_).append (bump.enlarge ?_))
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_start]; omega
    · intro i hi
      rw [Spill.mem_save, caller_length, show (Spill.scratch baseReg).val = 20 from rfl] at hi
      rw [mem_start, free]; omega
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_start]; omega
  have old (j : ℕ) (hj : 265 ≤ j) (out : j < F+4 ∨ free F ≤ j) :
      u j = m j := full.frame j (by rw [mem_start]; omega)
  have stack : Stack F m u := by
    refine ⟨lo, h.ptr, (bump.frame 257 (by decide)).trans
      ((unchanged 257 (by decide) (by decide)).trans stored), ?_,
      fun j hj lt => old j hj (.inl (by omega))⟩
    intro i hi
    exact (bump.frame (F+4+i) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      ((cells i hi).trans (low i hi))
  refine ⟨u, full, ⟨stack, le_rfl, port, ?_, ?_⟩, ?_⟩
  · intro i hi ne
    unfold Caller at hi
    exact full.frame _ (by rw [mem_start]; omega)
  · intro j hj
    exact (old j (by unfold free at hj; omega) (.inr hj)).trans
      (h.clean _ (by unfold free at hj; omega))
  · intro i hi
    exact (old _ (by omega) (.inl (by omega))).trans (h.clean _ (by omega))

#print axioms Stack.words
#print axioms Stack.break_cell
#print axioms Stack.quota_cell
#print axioms Ready.quota
#print axioms Stack.keep
#print axioms Completed.stack
#print axioms Completed.read
#print axioms of_output
#print axioms caller_index
#print axioms caller_bits
#print axioms start_checked

end CVPRelease.OrderFrame
