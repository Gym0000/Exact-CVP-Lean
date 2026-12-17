import ExactCVP.ReleaseTagsRaw

/-!
# Meaning of the resident acceptance bit

The bit certifies framing and the true marker. The tail is a tagged bit
string. Integer decoding and subsequent vector checks are separate tasks.
All uses of the specification observer occur in proofs about stored data.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory State readBits WellFormedBuffer bits space)

variable {P : Program} {s t : State} {F out pc cap j n d : ℕ} {g m u : Memory}
  {xs : List Bool}

theorem stores_true_iff (hd : m 0 = (n : ℤ)) :
    (∃ xs, Spec.Stores m (true :: xs)) ↔ 0 < n ∧ m 1 = 2 ∧ AllTags m n := by
  have len : (readBits m).length = n := by rw [readBits, List.length_ofFn, hd, Int.toNat_natCast]
  have first (pos : 0 < n) : (readBits m)[0]? = some true ↔ m 1 = 2 := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [readBits]
  have wf : WellFormedBuffer m ↔ AllTags m n := by
    rw [WellFormedBuffer, hd, Int.toNat_natCast, and_iff_right (Int.natCast_nonneg _)]
    constructor
    · intro h i hi
      simpa only [IsTag, Nat.add_comm 1 i] using h ⟨i, hi⟩
    · rintro h ⟨i, hi⟩
      simpa only [IsTag, Nat.add_comm 1 i] using h i hi
  constructor
  · rintro ⟨ys, ok, eq⟩
    have pos : 0 < n := by rw [eq, List.length_cons] at len; omega
    exact ⟨pos, (first pos).mp (by rw [eq]; rfl), wf.mp ok⟩
  · rintro ⟨pos, mark, valid⟩
    have head := (first pos).mpr mark
    cases eq : readBits m with
    | nil => simp [eq] at head
    | cons b ys =>
      simp [eq] at head
      exact ⟨ys, wf.mpr valid, by rw [eq, head]⟩

/-- A decoder can consume exactly this interval. This includes the empty
tail, where the pointer may be the first address past the buffer. -/
structure Ready (out : ℕ) (m : Memory) (xs : List Bool) : Prop where
  accepted : m 225 = 1
  ptr : m 226 = ↑(out+2 : ℕ)
  len : m 227 = (xs.length : ℤ)
  stored : Spec.Stores (Export.view out m) (true :: xs)
  tags : Pilot.B.Tagged m (out+2) xs

theorem tail_tags (stored : Spec.Stores (Export.view out m) (true :: xs)) :
    Pilot.B.Tagged m (out+2) xs := by
  intro i
  have h := (Export.tags_of_stores stored).2 ⟨i.val+1, by simp⟩
  rw [show out+2+i.val = out+1+(i.val+1) by omega]
  simpa [Pilot.B.tag] using h

namespace Raw

/-- The authorization is a separate conjunct, also for a valid nonempty
raw buffer. No condition is imposed on the trailing cells. -/
theorem stores_iff (r : Raw P F out pc n g s t) :
    t.mem 225 = 1 ↔ s.mem 224 = 1 ∧
      ∃ xs, Spec.Stores (Export.view out t.mem) (true :: xs) := by
  have hd : Export.view out s.mem 0 = (n : ℤ) := r.header
  have cell (i : ℕ) (hi : i < n) : Export.view out s.mem (i+1) = g (i+1) := by
    rw [Export.view_apply, Nat.add_comm i 1, ← Nat.add_assoc, r.buffer.payload i hi]
  rw [r.report.2, r.saved.view, stores_true_iff hd, Accepts]
  refine and_congr_right fun _ => and_congr_right fun pos => ?_
  rw [show Export.view out s.mem 1 = g 1 from cell 0 pos]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro valid i hi
    rw [cell i hi]
    exact valid i hi
  · intro valid i hi
    rw [← cell i hi]
    exact valid i hi

theorem ready (r : Raw P F out pc n g s t) (auth : s.mem 224 = 1)
    (stored : Spec.Stores (Export.view out t.mem) (true :: xs)) : Ready out t.mem xs := by
  have hd : t.mem out = (n : ℤ) := (r.saved.above _ (by have := r.buffer.low; omega)).trans r.header
  have eq := (Export.tags_of_stores stored).1
  rw [List.length_cons] at eq
  exact ⟨r.stores_iff.mpr ⟨auth, xs, stored⟩, r.ptr, r.len.trans (by omega), stored,
    tail_tags stored⟩

theorem ready_iff (r : Raw P F out pc n g s t) :
    t.mem 225 = 1 ↔ ∃ xs, Ready out t.mem xs := by
  constructor
  · intro accepted
    obtain ⟨auth, xs, stored⟩ := r.stores_iff.mp accepted
    exact ⟨xs, r.ready auth stored⟩
  · rintro ⟨_, ready⟩
    exact ready.accepted

theorem failure_marker (r : Raw P F out pc n g s t)
    (bad : Spec.Stores (Export.view out s.mem) (false :: xs)) : t.mem 225 = 0 := by
  apply r.report.1.resolve_right
  intro ok
  obtain ⟨_, ys, good⟩ := r.stores_iff.mp ok
  rw [r.saved.view] at good
  cases Wire.stores_unique bad good

end Raw

/-- Under authorization the declared spans agree word for word, hence
all public stored replies agree in both directions. -/
theorem stores_congr (hd : m 0 = u 0)
    (same : ∀ i < (u 0).toNat, m (1+i) = u (1+i)) :
    Spec.Stores m xs ↔ Spec.Stores u xs := by
  have wf : WellFormedBuffer m ↔ WellFormedBuffer u := by
    rw [WellFormedBuffer, WellFormedBuffer, hd]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [same i i.isLt]
  have obs : readBits m = readBits u := by
    apply List.ext_getElem
    · rw [readBits, readBits, List.length_ofFn, List.length_ofFn, hd]
    · intro i _ hi
      rw [readBits, List.length_ofFn] at hi
      simp only [readBits, List.getElem_ofFn, same i hi]
  rw [Spec.Stores, Spec.Stores, wf, obs]

namespace Returned

theorem stores (r : Returned P F out pc cap j g s t) (valid : Export.Valid cap j (g 0)) :
    Spec.Stores (Export.view out t.mem) xs ↔ Spec.Stores g xs := by
  obtain ⟨_, hd, tags⟩ := r.result.good valid
  apply stores_congr (show Export.view out t.mem 0 = g 0 from hd)
  intro i hi
  rw [Export.view_apply, ← Nat.add_assoc, tags i hi]

theorem authorized (r : Returned P F out pc cap j g s t) :
    s.mem 224 = 1 ↔ Export.Valid cap j (g 0) := by
  rw [r.initial.status]
  split
  · next ok => exact iff_of_true rfl ok
  · next bad => exact iff_of_false (by decide) bad

/-- Exact guest characterization. Both bounds are needed when the
journal length is just a number and no coverage witness is assumed. -/
theorem guest_iff (r : Returned P F out pc cap j g s t) :
    t.mem 225 = 1 ↔ ∃ xs, Spec.Stores g (true :: xs) ∧
      (true :: xs).length ≤ cap ∧ (true :: xs).length ≤ j := by
  rw [r.toRaw.stores_iff, r.authorized]
  constructor
  · rintro ⟨ok, ys, here⟩
    have guest := (r.stores ok).mp here
    have len := Wire.stores_length guest
    unfold Export.Valid at ok
    exact ⟨ys, guest, by omega, by omega⟩
  · rintro ⟨ys, guest, lim, cover⟩
    have len := Wire.stores_length guest
    have nonneg := guest.1.1
    have ok : Export.Valid cap j (g 0) := by unfold Export.Valid; omega
    exact ⟨ok, ys, (r.stores ok).mpr guest⟩

theorem ready_of_stores (r : Returned P F out pc cap j g s t)
    (stored : Spec.Stores g (true :: xs)) (fits : (true :: xs).length ≤ cap)
    (covered : (true :: xs).length ≤ j) : Ready out t.mem xs := by
  have ok := r.guest_iff.mpr ⟨xs, stored, fits, covered⟩
  have auth := (r.toRaw.success ok).1
  exact r.toRaw.ready auth ((r.stores (r.authorized.mp auth)).mpr stored)

/-- A canonical reply already exported in memory goes through unchanged.
No journal or capacity side condition is required for a resident answer. -/
theorem answer (r : Returned P F out pc cap j g s t) {z : Spec.Coeff d}
    (stored : Spec.Stores (Export.view out s.mem) (Spec.answer z)) :
    Ready out t.mem (CVPBase.Encoding.encode (List.ofFn z)) := by
  have len := (Export.tags_of_stores stored).1
  rw [Spec.answer, List.length_cons] at len
  have valid : Export.Valid cap j (g 0) := by
    by_contra h
    have zero := (r.initial.bad h).2
    omega
  exact r.toRaw.ready (r.authorized.mpr valid) (by rw [r.saved.view]; exact stored)

theorem answer_of_guest (r : Returned P F out pc cap j g s t) {z : Spec.Coeff d}
    (stored : Spec.Stores g (Spec.answer z)) (fits : (Spec.answer z).length ≤ cap)
    (covered : (Spec.answer z).length ≤ j) :
    Ready out t.mem (CVPBase.Encoding.encode (List.ofFn z)) :=
  r.ready_of_stores stored fits covered

theorem invalid_guest (r : Returned P F out pc cap j g s t) (bad : ¬WellFormedBuffer g) :
    t.mem 225 = 0 := by
  apply r.report.1.resolve_right
  intro ok
  obtain ⟨_, stored, _⟩ := r.guest_iff.mp ok
  exact bad stored.1

/-- A huge signed word anywhere in the declared payload forces rejection.
An invalid header is handled even when this position was never copied. -/
theorem junk (r : Returned P F out pc cap j g s t) {i : ℕ} (hi : i < (g 0).toNat)
    (bad : g (i+1) ≤ 0 ∨ 3 ≤ g (i+1)) : t.mem 225 = 0 := by
  apply r.invalid_guest
  intro wf
  have cell := wf.2 ⟨i, hi⟩
  change g (1+i) = 1 ∨ g (1+i) = 2 at cell
  rw [Nat.add_comm] at cell
  omega

end Returned

#print axioms Raw.stores_iff
#print axioms Returned.guest_iff
#print axioms Returned.answer
#print axioms Returned.junk

end CVPRelease.Tags
