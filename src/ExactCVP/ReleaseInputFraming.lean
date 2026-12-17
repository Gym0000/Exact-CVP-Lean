import ExactCVP.ReleaseInputCount

/-!
# Exact success and rejection at a live return

The standalone image has a unique live exit. Comparing two possible framing
descriptions there identifies both their observed integer lists and their
status bits. This argument does not require canonical magnitudes or signs.
-/

namespace CVPRelease.Input

open CVPBase.Encoding

variable {xs tail : List Bool} {fs : List Signed} {j : ℕ} {z : LinftySVP.Algorithm.State}

/-- A complete prefix with an empty or truncated suffix. The returned count
comes from the very same two instructions in all enclosing programs. -/
theorem framed_run (wire : xs = pack fs ++ tail) (ending : tail = [] ∨ Truncated tail) :
    ∃ j z, ∀ P : LinftySVP.Algorithm.Program, LinftySVP.Algorithm.Structured.At P 0 loader →
      Loaded P xs tail (fs.map Signed.integer) j z ∧ Counted P xs (fs.map Signed.integer) j z := by
  obtain ⟨j, z, h⟩ := placed_run
    (s := LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs))
    (LinftySVP.Algorithm.Structured.At.self loader) rfl rfl wire ending
  have fit : (fs.map Signed.integer).length ≤ xs.length := by
    rw [wire, List.length_append, List.length_map]
    have := count_le fs
    omega
  exact ⟨j, z, fun _ place => ⟨h.link place, count_in_loader h fit place⟩⟩

/-- A complete field list may use redundant leading zeroes or a signed zero.
The status bit tests framing, without enforcing canonicality. -/
theorem framing_status (h : Loaded loader xs tail (fs.map Signed.integer) j z)
    (wire : xs = pack fs ++ tail) (ending : tail = [] ∨ Truncated tail) :
    (z.mem 9 = 1 ↔ ∃ gs, xs = pack gs) ∧
    (z.mem 9 = 0 ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest) := by
  have here := LinftySVP.Algorithm.Structured.At.self loader
  constructor
  · constructor
    · intro ok
      rcases ending with rfl | bad
      · exact ⟨fs, by simpa using wire⟩
      · rw [h.result.status, ite_eq_right bad.1] at ok
        contradiction
    · rintro ⟨gs, eq⟩
      obtain ⟨k, v, hosts⟩ := framed_run (fs := gs) (xs := xs) (tail := [])
        (by simpa using eq) (Or.inl rfl)
      have g := (hosts loader here).1
      rw [(Loaded.unique h g).2]
      exact g.result.status
  · constructor
    · intro failed
      rcases ending with rfl | bad
      · rw [h.result.status, ite_eq_left rfl] at failed
        contradiction
      · exact ⟨fs, tail, wire, bad⟩
    · rintro ⟨gs, rest, eq, bad⟩
      obtain ⟨k, v, hosts⟩ := framed_run eq (Or.inr bad)
      have g := (hosts loader here).1
      rw [(Loaded.unique h g).2, g.result.status, ite_eq_right bad.1]

/-- Total raw-input law, including what the loader actually rejects. The
program and random suffix can be chosen after the exit state and duration. -/
theorem all_inputs (xs : List Bool) :
    ∃ fs tail j z, xs = pack fs ++ tail ∧ (tail = [] ∨ Truncated tail) ∧
      (z.mem 9 = 1 ↔ ∃ gs, xs = pack gs) ∧
      (z.mem 9 = 0 ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest) ∧
      ∀ P : LinftySVP.Algorithm.Program, LinftySVP.Algorithm.Structured.At P 0 loader →
        Loaded P xs tail (fs.map Signed.integer) j z ∧ Counted P xs (fs.map Signed.integer) j z := by
  obtain ⟨fs, tail, wire, ending⟩ := decompose xs
  obtain ⟨j, z, hosts⟩ := framed_run wire ending
  have h := (hosts loader (LinftySVP.Algorithm.Structured.At.self loader)).1
  obtain ⟨ok, bad⟩ := framing_status h wire ending
  exact ⟨fs, tail, j, z, wire, ending, ok, bad, hosts⟩

end CVPRelease.Input

#print axioms CVPRelease.Input.framed_run
#print axioms CVPRelease.Input.framing_status
#print axioms CVPRelease.Input.all_inputs
