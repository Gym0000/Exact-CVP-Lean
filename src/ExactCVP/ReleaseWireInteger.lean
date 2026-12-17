import ReleaseSpec

/-!
# Recovering the integer stream

First separate a unary width, then the corresponding digits and the sign.
All three steps allow an arbitrary trailing bit string.
-/

namespace CVPRelease.Wire

open CVPBase.Encoding

private theorem unary_split {k l : ℕ} {xs ys : List Bool}
    (h : List.replicate k true ++ false :: xs = List.replicate l true ++ false :: ys) :
    k = l ∧ xs = ys := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simpa using h
    | succ l => simp [List.replicate_succ] at h
  | succ k ih =>
    cases l with
    | zero => simp [List.replicate_succ] at h
    | succ l =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- A complete field at the start of a stream determines both its record and its suffix.
This even holds for records with nonminimal digits or negative zero. -/
theorem wire_split {f g : Signed} {xs ys : List Bool}
    (h : f.wire ++ xs = g.wire ++ ys) : f = g ∧ xs = ys := by
  simp only [Signed.wire, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨width, payload⟩ := unary_split h
  obtain ⟨digits, rest⟩ := List.append_inj payload width
  obtain ⟨sign, suffix⟩ := List.cons.inj rest
  exact ⟨by cases f; cases g; congr, suffix⟩

/-- Concatenation of signed fields determines the entire list, with no field count. -/
theorem pack_injective : Function.Injective pack := by
  intro fs
  induction fs with
  | nil =>
    intro gs h
    have bound := count_le gs
    rw [← h, pack_nil, List.length_nil] at bound
    exact (List.eq_nil_of_length_eq_zero (by omega : gs.length = 0)).symm
  | cons f fs ih =>
    intro gs h
    cases gs with
    | nil =>
      have bound := count_le (f :: fs)
      rw [h, pack_nil, List.length_nil, List.length_cons] at bound
      omega
    | cons g gs =>
      rw [pack_cons, pack_cons] at h
      obtain ⟨rfl, tail⟩ := wire_split h
      exact congrArg (f :: ·) (ih tail)

/-- Canonical signed, self-delimiting encodings recover the original integer list. -/
theorem encode_injective : Function.Injective encode := by
  intro xs ys h
  have fields : xs.map Signed.ofInt = ys.map Signed.ofInt := pack_injective h
  simpa only [integers_ofInt] using congrArg (List.map Signed.integer) fields

end CVPRelease.Wire
