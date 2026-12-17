import ExactCVP.ReleaseWire
import ExactCVP.Base
import ExactCVP.ReleaseWriterStream

/-!
# Physical writer for one canonical integer

* `writer` is the fixed coin-free text. `writer_trace` gives its exact
  instruction count, frame and write prefix.
* `writer_runs` is the bounded interface for a caller's window.
  `writer_runs_of_bound` chooses a sufficient word budget from `k`.
* `writer_placed` and `Placed.resume` describe the return and the unused
  fuel at any location of a caller program.
* `writer_append`, `writer_then` and `writer_cons` compose one field with
  a stream. The caller controls how it obtains the next integer.

The physical output starts at the supplied cursor. There is no header
write, output relocation, extra buffer or final halt in this fragment.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPBase.Encoding Pilot.B

variable {w : Window} {m : Memory} {z : ℤ} {q k : ℕ}

/-- The same buffer as a list of physical RAM words. -/
theorem Result.words {u : Memory} (out : Result m z q u) :
    WordsAt u q ((Signed.ofInt z).wire.map tag) := by
  rintro ⟨i, hi⟩
  rw [List.length_map] at hi
  simpa only [List.get_eq_getElem, Fin.val_mk, List.getElem_map] using out.tagged ⟨i, hi⟩

/-- Placement with the operand budget computed from the input bound.
The caller need only provide the two registers, capacity and live code. -/
theorem writer_placed_of_bound {P : Program} {s : State}
    (input : s.mem 200 = z) (cursor : s.mem 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k) (live : s.halted = false)
    (atCode : At P s.pc (fragment ctl (lowered writer) s.pc)) :
    ∃ u, Placed (fieldWindow w k) P s u z q :=
  writer_placed input cursor lo (field_fits (w := fieldWindow w k) capacity bound)
    (data_word (bound.trans (le_max_right ..))) live atCode

/-- The exact writes fit in the caller's reserved scratch and capacity. -/
theorem writes_subset (q : ℕ) (bound : bits z ≤ k) :
    writes q (Signed.ofInt z).wire.length ⊆ rg 20 40 ∪ {ctl, 201} ∪ rg q (2*k+2) := by
  intro a ha
  rw [mem_writes, field_length] at ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    show ctl = 256 from rfl]
  omega

/-- Static capacity interface for enclosing loops. The cursor advances by
the true length and all unused capacity is preserved. The exact frame and
prefix are available directly from `writer_runs`. -/
theorem writer_bounded
    (input : m 200 = z) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits z ≤ k)
    (word : bits z ≤ (w.env 0).width) :
    Runs w writer m (20 * (k+1)) (rg 20 40 ∪ {ctl, 201} ∪ rg q (2*k+2))
      (fun u => Tagged u q (Signed.ofInt z).wire ∧
        u 201 = ((q + (Signed.ofInt z).wire.length : ℕ) : ℤ) ∧
        u 200 = z ∧ (∀ i : ℕ, 202 ≤ i → i ≤ 255 → u i = m i) ∧
        ∀ a, q + (Signed.ofInt z).wire.length ≤ a → u a = m a) := by
  apply (writer_runs input cursor lo capacity bound word).mono (writes_subset q bound)
    (ticks_linear k)
  intro u fr out
  refine ⟨out.tagged, out.cursor, out.input, out.kept, ?_⟩
  intro a ha
  exact fr a (by rw [mem_writes]; omega)

/-- The empty magnitude still writes two false tags. This run needs just
two output cells and works even with data width zero. -/
theorem writer_zero
    (input : m 200 = 0) (cursor : m 201 = (q : ℤ)) (lo : 257 < q)
    (capacity : q + 2 ≤ w.hi) :
    Runs w writer m 20 (writes q 2)
      (fun u => Tagged u q [false, false] ∧ u q = 1 ∧ u (q+1) = 1 ∧
        u 201 = ((q+2 : ℕ) : ℤ) ∧ u 200 = 0 ∧
        ∀ i : ℕ, 202 ≤ i → i ≤ 255 → u i = m i) := by
  have hz : (Signed.ofInt 0).wire = [false, false] := by
    simp [Signed.ofInt, Signed.wire]
  have len : (Signed.ofInt 0).wire.length = 2 := by rw [hz]; rfl
  have h := writer_runs_exact input cursor lo (w := w) (by rwa [len]) (Nat.zero_le _)
  rw [len] at h
  apply h.result
  intro u _ out
  have tags := out.tagged
  rw [hz] at tags
  exact ⟨tags, tags ⟨0, by decide⟩, tags ⟨1, by decide⟩, by rw [out.cursor, len],
    out.input, out.kept⟩

/-- Appending one coefficient extends the public successful answer,
including the transition from a lone success tag to the first field. -/
theorem writer_answer_last {p n : ℕ} (x : Spec.Coeff (n+1))
    (input : m 200 = x (Fin.last n))
    (prior : Emitted p (Spec.answer (fun i : Fin n => x i.castSucc)) m)
    (lo : 257 < p)
    (position : q = p + (Spec.answer (fun i : Fin n => x i.castSucc)).length)
    (capacity : q + 2*k + 2 ≤ w.hi) (bound : bits (x (Fin.last n)) ≤ k)
    (word : bits (x (Fin.last n)) ≤ (w.env 0).width) :
    Runs w writer m (ticks k) (writes q (Signed.ofInt (x (Fin.last n))).wire.length)
      (fun u => Result m (x (Fin.last n)) q u ∧ Emitted p (Spec.answer x) u) := by
  rw [Spec.answer, List.ofFn_succ', List.concat_eq_append]
  exact writer_append (lead := [true]) (done := List.ofFn (fun i : Fin n => x i.castSucc))
    input prior lo position capacity bound word

end CVPRelease.Writer

#print axioms CVPRelease.Writer.writer
#print axioms CVPRelease.Writer.Result.words
#print axioms CVPRelease.Writer.writer_placed_of_bound
#print axioms CVPRelease.Writer.writer_runs_width
#print axioms CVPRelease.Writer.Placed.frame_at
#print axioms CVPRelease.Writer.writer_bounded
#print axioms CVPRelease.Writer.writer_zero
#print axioms CVPRelease.Writer.writer_answer_last
