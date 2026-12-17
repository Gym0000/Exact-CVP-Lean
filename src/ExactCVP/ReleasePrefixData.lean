import ExactCVP.ReleasePrefixScan

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Prefix

/-- Values in an input buffer, with an irrelevant default beyond its end. -/
def word (xs : List ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0

theorem word_eq {xs : List ℤ} {i : ℕ} (hi : i < xs.length) :
    word xs i = xs[i] := by simp [word, hi]

theorem word_mem {xs : List ℤ} {i : ℕ} (hi : i < xs.length) :
    word xs i ∈ xs := by rw [word_eq hi]; exact List.getElem_mem hi

theorem table_words {m : Memory} {p : ℕ} {xs : List ℤ} (h : WordsAt m p xs) :
    Table m p xs.length (word xs) := by
  intro i hi
  rw [word_eq hi]
  exact wordsAt_get h i hi

theorem Table.words {m : Memory} {q n : ℕ} {x : ℕ → ℤ} (h : Table m q n x)
    {xs : List ℤ} (len : xs.length = n) (value : ∀ i (hi : i < xs.length), x i = xs[i]) :
    WordsAt m q xs := by
  intro i
  exact (h i.val (len ▸ i.isLt)).trans (value _ i.isLt)

/-- Writing a word uses only the destination base and loop index for addressing.
The value in register 25 need not fit in an address. -/
def publish : Text :=
  .seq (.atom (.add r[23] r[201] r[21])) (.atom (.store r[23] r[25]))

variable {w : Window} {p q n i : ℕ} {m : Memory}

theorem publish_run (h : Layout w p q n) (hi : i < n) (dest : m 201 = (q : ℤ))
    (idx : m 21 = (i : ℤ)) (wide : bits (m 25) ≤ (w.env 0).width) :
    Build.Trace w (stepWrites q n) publish m
      ((m.update 23 ((q+i : ℕ) : ℤ)).update (q+i) (m 25)) 2 := by
  have top := h.writeEnd
  have a := Build.add_run (m := m) r[23] r[201] r[21] h.room (E := stepWrites q n)
    (by simp) (by rw [show r[201].val = 201 from rfl, dest]; exact address_word (by omega))
    (by rw [show r[21].val = 21 from rfl, idx]; exact address_word (by omega))
  change Build.Trace w _ _ _ (m.update 23 (m 201 + m 21)) 1 at a
  rw [dest, idx, ← Nat.cast_add] at a
  let v := m.update 23 ((q+i : ℕ) : ℤ)
  have old : v 25 = m 25 := by simp [v, Finsupp.update_apply]
  have b := Build.store_run (m := v) r[23] r[25] (q+i) h.room (E := stepWrites q n)
    (by rw [mem_stepWrites]; omega) (by simp [v]) (by omega) (old ▸ wide)
  change Build.Trace w _ _ _ (v.update (q+i) (v 25)) 1 at b
  rw [old] at b
  exact a.seq b

/-- Extend the stored prefix by one cell. The arithmetic preceding the store
is witnessed by a one-instruction trace, including its operand bounds. -/
theorem extend_run {y : ℕ → ℤ} {op : Text} (h : Layout w p q n) (hi : i < n)
    (dest : m 201 = (q : ℤ)) (idx : m 21 = (i : ℤ)) (prev : Table m q i y)
    (arith : Build.Trace w (stepWrites q n) op m (m.update 25 (y i)) 1)
    (wide : bits (y i) ≤ (w.env 0).width) :
    Runs w (.seq op publish) m 3 (stepWrites q n)
      (fun u => u 25 = y i ∧ u 26 = m 26 ∧ Table u q (i+1) y) := by
  have low := h.dst
  let v := m.update 25 (y i)
  have b := publish_run (m := v) h hi
    (by simp [v, Finsupp.update_apply, dest]) (by simp [v, Finsupp.update_apply, idx])
    (by simpa [v] using wide)
  have t := arith.seq b
  refine ⟨_, _, t.steps, le_rfl, ⟨?_, ?_, ?_⟩, t.frame, t.writes⟩
  · simp [v, Finsupp.update_apply, show 25 ≠ q+i by omega]
  · simp [v, Finsupp.update_apply, show 26 ≠ q+i by omega]
  · intro a ha
    by_cases eq : a = i
    · subst a
      simp [v]
    · have lt : a < i := by omega
      simp [v, Finsupp.update_apply, eq, show q+a ≠ 23 by omega, show q+a ≠ 25 by omega,
        prev a lt]

/-- Only the input and output words, scratch registers 20 through 27 and the
compiler control word enter the layout argument. This consequence gives the
original input back as an array even for adjacent buffers. -/
theorem Layout.words {u : Memory} {xs : List ℤ} {l : ℕ} (h : Layout w p q xs.length)
    (hl : l ≤ xs.length) (fr : SameOutside (writes q l) m u) (src : WordsAt m p xs) :
    WordsAt u p xs := by
  intro i
  exact (h.source hl fr i.isLt).trans (src i)

end CVPRelease.Prefix
