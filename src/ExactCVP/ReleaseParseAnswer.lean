import ExactCVP.ReleaseParseDynamic
import ExactCVP.ReleaseParseRank

/-! # Rank-checked canonical answers and agreement of the two calling conventions -/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State Memory bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open CVPBase.Encoding
open CVPBase.IntegerStream (Slice)
open CVPBase.IntegerInput (observe)
open Spec (Coeff)

variable {P : Program} {s t u : State} {a d F j n r : ℕ} {xs tail rest : List Bool}
  {fs gs : List Signed} {z : Coeff n} {m v : Memory}

/-- Zero means exactly a partial final record or the wrong number of complete records.
A partial record is rejected even when the completed count alone would match. -/
theorem Checked.reject_iff (h : Checked P s a F n xs fs tail j t u) :
    u.mem 2 = 0 ↔ (∃ gs ys, xs = pack gs ++ ys ∧ Truncated ys) ∨
      (∃ gs, xs = pack gs ∧ gs.length ≠ n) := by
  rw [h.flag, ← h.result.split.incomplete_iff]
  constructor
  · intro bad
    by_cases empty : tail = []
    · refine Or.inr ⟨fs, by simpa [empty] using h.result.split.wire, ?_⟩
      intro eq
      rw [ite_eq_left ⟨empty, eq⟩] at bad
      contradiction
    · exact Or.inl empty
  · intro fail
    apply ite_eq_right
    rintro ⟨empty, eq⟩
    rcases fail with bad | ⟨gs, wire, wrong⟩
    · exact bad empty
    · have same := (h.result.split.unique (gs := gs) (ys := [])
        ⟨by simpa using wire, Or.inl rfl⟩).1
      exact wrong (same ▸ eq)

theorem Coefficients.keep_rank (h : Coefficients z m) (fr : SameOutside {2, 3} m v) :
    Coefficients z v := by
  have table (i : ℕ) : v (30 + i) = m (30 + i) := fr _ (by simp; omega)
  have count : v 11 = m 11 := fr _ (by simp)
  refine ⟨(fr _ (by simp)).trans h.success, count.trans h.count, (fr _ (by simp)).trans h.next,
    ?_, fun i => (table _).trans (h.words i), fun i => (table _).trans (h.value i),
    fun i => by rw [table, h.width], ?_⟩
  · rw [← h.observed]
    apply List.ext_getElem
    · simp [observe, count]
    · intro i _ _
      simp only [observe, List.getElem_ofFn, table]
  · simpa only [table] using h.total

/-- Rank r may differ from the true rank n. In either case the coefficients
are available and the framing bit remains one. -/
theorem checked_answer_placed (place : At P s.pc (checkedCode s.pc))
    (live : s.halted = false) (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑(payload z).length)
    (raw : Slice s.mem a (payload z)) (gap : 30 + (payload z).length ≤ a)
    (cap : a + (payload z).length ≤ F) (expected : s.mem 12 = ↑r) :
    ∃ j t u, Checked P s a F r (payload z) (fields z) [] j t u ∧
      Coefficients z u.mem ∧ u.mem 2 = (if n = r then 1 else 0) ∧
      SameOutside (writes n) s.mem u.mem := by
  unfold checkedCode at place
  have next := place.right
  rw [code_length] at next
  obtain ⟨j, t, h, values, _, _⟩ := answer_placed place.left live ptr len raw gap cap
  obtain ⟨u, done⟩ := h.then_rank next expected (by omega) cap
  exact ⟨j, t, u, done, values.keep_rank done.test.frame,
    by simpa using done.flag, by simpa using done.toSegment.frame⟩

/-- Equal input tags force identical field boundaries, rejection decisions,
counts and committed words in the two physical tables. This includes
noncanonical records. The cursor on truncation is convention-specific. -/
theorem results_agree {b : ℕ} (low : Result a xs fs tail m)
    (high : Dynamic.Result d b xs gs rest v) :
    fs = gs ∧ tail = rest ∧ m 9 = v 9 ∧ m 11 = v 11 ∧
      ∀ i < fs.length, m (30 + i) = v (d + i) ∧
        bits (m (30 + i)) = bits (v (d + i)) := by
  obtain ⟨rfl, rfl⟩ := low.split.unique high.split
  refine ⟨rfl, rfl, low.exit.flag.trans high.flag.symm, low.count.trans high.count.symm, ?_⟩
  intro i hi
  rw [(low.field i hi).1, (high.field i hi).1]
  exact ⟨rfl, rfl⟩

end CVPRelease.Parse

#print axioms CVPRelease.Parse.Checked.reject_iff
#print axioms CVPRelease.Parse.checked_answer_placed
#print axioms CVPRelease.Parse.results_agree
