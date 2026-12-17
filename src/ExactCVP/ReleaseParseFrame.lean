import ExactCVP.ReleaseInput
import ExactCVP.ReleaseWire
import CVPBase.Encoding.Stream

/-!
# Framing an arbitrary tagged slice

The split into complete fields and a possible truncated suffix is unique
even before taking integer values. This distinction matters for redundant
digits and for the two signs of zero.
-/

namespace CVPRelease.Parse

open CVPBase.Encoding CVPBase.IntegerStream
open LinftySVP.Algorithm (Memory bits)
open RSA.RAM.Lib (WordsAt)

variable {a L F : ℕ} {m : Memory} {xs ys tail : List Bool} {fs gs : List Signed}

/-- The only restriction on the source cells is membership in the tag alphabet. -/
def Tagged (m : Memory) (a L : ℕ) : Prop :=
  ∀ j < L, m (a + j) = 1 ∨ m (a + j) = 2

/-- Read exactly the declared interval, including its false bits. -/
def read (m : Memory) (a L : ℕ) : List Bool :=
  List.ofFn fun i : Fin L => decide (m (a + i.val) = 2)

@[simp] theorem read_length (m : Memory) (a L : ℕ) : (read m a L).length = L :=
  List.length_ofFn

theorem Tagged.slice (h : Tagged m a L) : Slice m a (read m a L) := by
  intro j hj
  rw [read_length] at hj
  rcases h j hj with tag | tag <;> simp [read, tag]

theorem slice_read (h : Slice m a xs) : read m a xs.length = xs := by
  apply List.ext_getElem (read_length ..)
  intro i _ hi
  simp [read, h i hi]

theorem slice_tagged (h : Slice m a xs) : Tagged m a xs.length := by
  intro i hi
  rw [h i hi]
  split <;> simp

/-- The pointer and length live in registers 1 and 0. No condition is
placed on the initial scratch contents or on the bank at and beyond F. -/
structure Source (m : Memory) (a L F : ℕ) : Prop where
  ptr : m 1 = ↑a
  len : m 0 = ↑L
  tags : Tagged m a L
  gap : 30 + L ≤ a
  cap : a + L ≤ F

/-- A maximal list of fields with all the original digits and sign tags. -/
structure Framing (xs : List Bool) (fs : List Signed) (tail : List Bool) : Prop where
  wire : xs = pack fs ++ tail
  ending : tail = [] ∨ Truncated tail

theorem split_exists (xs : List Bool) : ∃ fs tail, Framing xs fs tail := by
  obtain ⟨fs, t, w, e⟩ := decompose xs
  exact ⟨fs, t, w, e⟩

private theorem no_field (f : Signed) (ys : List Bool) :
    ¬ (f.wire ++ ys = [] ∨ Truncated (f.wire ++ ys)) := by
  have len : (f.wire ++ ys).length = 2 * f.digits.length + 2 + ys.length := by simp
  rintro (empty | ⟨_, k, rest, eq, _, short⟩)
  · rw [empty, List.length_nil] at len
    omega
  have total := congrArg List.length eq
  rw [len, List.length_append, List.length_replicate] at total
  have less : f.digits.length < k := by omega
  have tag := congrArg (fun bs : List Bool => bs[f.digits.length]?) eq
  simp [Signed.wire, List.getElem?_append_left,
    less] at tag

/-- In particular a partial record cannot be reinterpreted as a different
complete field by choosing a shorter unary width. -/
theorem Framing.unique (h : Framing xs fs tail) (g : Framing xs gs ys) :
    fs = gs ∧ tail = ys := by
  induction fs generalizing gs xs with
  | nil =>
    have eq : xs = tail := by simpa using h.wire
    subst xs
    cases gs with
    | nil => exact ⟨rfl, by simpa using g.wire⟩
    | cons b bs =>
      have ending := h.ending
      rw [g.wire, pack_cons, List.append_assoc] at ending
      exact (no_field _ _ ending).elim
  | cons f fs ih =>
    cases gs with
    | nil =>
      have eq : xs = ys := by simpa using g.wire
      subst xs
      have ending := g.ending
      rw [h.wire, pack_cons, List.append_assoc] at ending
      exact (no_field _ _ ending).elim
    | cons b bs =>
      have eq := h.wire.symm.trans g.wire
      rw [pack_cons, pack_cons, List.append_assoc, List.append_assoc] at eq
      obtain ⟨rfl, rest⟩ := Wire.wire_split eq
      obtain ⟨rfl, rfl⟩ := ih (xs := pack fs ++ tail) ⟨rfl, h.ending⟩ ⟨rest, g.ending⟩
      exact ⟨rfl, rfl⟩

theorem Framing.count (h : Framing xs fs tail) :
    2 * fs.length + tail.length ≤ xs.length := by
  rw [h.wire, List.length_append]
  exact Nat.add_le_add_right (count_le fs) _

theorem Framing.width (h : Framing xs fs tail) {f : Signed} (hf : f ∈ fs) :
    f.digits.length ≤ xs.length := by
  rw [h.wire, List.length_append]
  exact (Input.digits_le_pack fs f hf).trans (Nat.le_add_right ..)

theorem Framing.complete_iff (h : Framing xs fs tail) :
    tail = [] ↔ ∃ gs, xs = pack gs := by
  constructor
  · intro empty
    exact ⟨fs, by simpa [empty] using h.wire⟩
  · rintro ⟨gs, eq⟩
    exact (h.unique (gs := gs) (ys := []) ⟨by simpa using eq, Or.inl rfl⟩).2

theorem Framing.incomplete_iff (h : Framing xs fs tail) :
    tail ≠ [] ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest := by
  constructor
  · intro ne
    exact ⟨fs, tail, h.wire, h.ending.resolve_left ne⟩
  · rintro ⟨gs, rest, eq, tr⟩
    rw [(h.unique ⟨eq, Or.inr tr⟩).2]
    exact tr.1

/-- Observations of the result concern the same memory as the source and
the cursors. The count controls the table even on the failure path. -/
structure Result (a : ℕ) (xs : List Bool) (fs : List Signed) (tail : List Bool)
    (u : Memory) : Prop where
  split : Framing xs fs tail
  exit : Exit (a + xs.length) (30 + fs.length) tail u
  table : WordsAt u 30 (fs.map Signed.integer)
  source : Slice u a xs

namespace Result

theorem count (r : Result a xs fs tail m) : m 11 = ↑fs.length := by
  simpa using r.exit.count

theorem status (r : Result a xs fs tail m) :
    (m 9 = 1 ↔ ∃ gs, xs = pack gs) ∧
    (m 9 = 0 ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest) := by
  rw [r.exit.flag, ← r.split.complete_iff, ← r.split.incomplete_iff]
  by_cases h : tail = [] <;> simp [h]

theorem field (r : Result a xs fs tail m) (i : ℕ) (hi : i < fs.length) :
    m (30 + i) = fs[i].integer ∧ bits (m (30 + i)) ≤ fs[i].digits.length ∧
      fs[i].digits.length ≤ xs.length := by
  have val := RSA.RAM.Lib.Compose.wordsAt_get r.table i (by simpa)
  rw [List.getElem_map] at val
  rw [val]
  exact ⟨rfl, integer_width _, r.split.width (List.getElem_mem _)⟩

/-- A truncated suffix leaves the cursor exactly halfway through that suffix,
rounded down. The next record has not been committed. -/
theorem rejected (r : Result a xs fs tail m) (bad : Truncated tail) :
    m 9 = 0 ∧ m 11 = ↑fs.length ∧ m 7 = ↑(30 + fs.length) ∧
      m 1 = ↑(a + (pack fs).length + tail.length / 2) ∧
      (m 1).toNat < a + xs.length := by
  have pos := List.length_pos_iff.mpr bad.1
  have cur := r.exit.cursor
  rw [r.split.wire, List.length_append] at cur ⊢
  exact ⟨r.exit.flag.trans (ite_eq_right bad.1), r.count, r.exit.out, by omega, by omega⟩

end Result
end CVPRelease.Parse

#print axioms CVPRelease.Parse.read
#print axioms CVPRelease.Parse.Framing.unique
#print axioms CVPRelease.Parse.Result.status
#print axioms CVPRelease.Parse.Result.field
#print axioms CVPRelease.Parse.Result.rejected
