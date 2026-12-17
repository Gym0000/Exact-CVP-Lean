import ExactCVP.ReleaseDecodeCode

/-!
# Address-independent semantics

Only the declared and bounded part of raw guest memory determines the
answer. A disallowed stream is identified with the empty scan. With
positive expected rank both cases necessarily report rejection.
-/

namespace CVPRelease.Decode

open LinftySVP.Algorithm (Memory bits readBits)
open CVPBase.Encoding
open Parse.Dynamic (push start scan_result)
open Spec (Coeff Stores)

variable {n cap d out : ℕ} {g m : Memory} {xs tail : List Bool} {fs : List Signed}
  {z : Coeff n}

/-- The bounded header, marker and tag test, expressed on guest cells alone. -/
def marked (cap : ℕ) (g : Memory) : Bool :=
  decide (0 < g 0 ∧ (g 0).toNat ≤ cap ∧ g 1 = 2 ∧
    ∀ i : Fin (g 0).toNat, g (i.val+1) = 1 ∨ g (i.val+1) = 2)

/-- The logical input of the dynamic parser. -/
noncomputable def stream (cap : ℕ) (g : Memory) :=
  if marked cap g then (readBits g).tail else []

theorem marked_iff : marked cap g = true ↔
    ∃ xs, Stores g (true :: xs) ∧ (true :: xs).length ≤ cap := by
  rw [marked, decide_eq_true_eq]
  constructor
  · rintro ⟨pos, fit, yes, tags⟩
    have len : g 0 = ((g 0).toNat : ℤ) := (Int.toNat_of_nonneg pos.le).symm
    obtain ⟨ys, stored⟩ := (Tags.stores_true_iff len).mpr
      ⟨by omega, yes, fun i hi => tags ⟨i, hi⟩⟩
    exact ⟨ys, stored, (Wire.stores_length stored).symm.le.trans fit⟩
  · rintro ⟨ys, stored, fits⟩
    have len : g 0 = ((g 0).toNat : ℤ) := (Int.toNat_of_nonneg stored.1.1).symm
    obtain ⟨pos, yes, tags⟩ := (Tags.stores_true_iff len).mp ⟨ys, stored⟩
    exact ⟨by omega, (Wire.stores_length stored).le.trans fits, yes,
      fun i => tags i.val i.isLt⟩

theorem stream_eq (stored : Stores g (true :: xs)) (fit : (true :: xs).length ≤ cap) :
    stream cap g = xs := by
  rw [stream, ite_eq_left (marked_iff.mpr ⟨xs, stored, fit⟩), stored.2]
  rfl

theorem stream_spec (good : marked cap g = true) :
    Stores g (true :: stream cap g) ∧ (true :: stream cap g).length ≤ cap := by
  obtain ⟨ys, stored, fit⟩ := marked_iff.mp good
  rw [stream_eq stored fit]
  exact ⟨stored, fit⟩

theorem stream_short (pos : 0 < cap) (g : Memory) : (stream cap g).length < cap := by
  by_cases h : marked cap g = true
  · exact (stream_spec h).2
  · simpa [stream, h] using pos

/-- Exactly the public successful-marker syntax with a complete list of
n fields. This predicate imposes no canonical spelling. -/
def Accepts (n cap : ℕ) (g : Memory) : Prop :=
  ∃ fs : List Signed, Stores g (true :: pack fs) ∧
    (true :: pack fs).length ≤ cap ∧ fs.length = n

theorem framed_iff (pos : 0 < n) (fr : Parse.Framing (stream cap g) fs tail) :
    tail = [] ∧ fs.length = n ↔ Accepts n cap g := by
  constructor
  · rintro ⟨rfl, size⟩
    have full : stream cap g = pack fs := by simpa using fr.wire
    have yes : marked cap g = true := by
      by_contra h
      have count := fr.count
      rw [stream, ite_eq_right h, List.length_nil] at count
      omega
    obtain ⟨stored, fit⟩ := stream_spec yes
    rw [full] at stored fit
    exact ⟨fs, stored, fit, size⟩
  · rintro ⟨gs, stored, fits, size⟩
    obtain ⟨same, empty⟩ := fr.unique (gs := gs) (ys := [])
      ⟨by rw [List.append_nil, stream_eq stored fits], Or.inl rfl⟩
    exact ⟨empty, same ▸ size⟩

/-- The reply to use in a kernel on standalone guest states. It contains
no host addresses, clock, journal, or arbitrary choice of a framing. -/
noncomputable def reply (n cap : ℕ) (g : Memory) : Option (Coeff n) :=
  let q := (stream cap g).foldl push start
  if q.phase.clean = 1 ∧ q.out.length = n then
    some (fun i => q.out[i.val]?.getD 0)
  else none

/-- Read a result from the caller only when the physical flag is set. -/
def observe (n d : ℕ) (m : Memory) : Option (Coeff n) :=
  if m 2 = 1 then some (fun i => m (d+i.val)) else none

theorem reply_framed (n : ℕ) (fr : Parse.Framing (stream cap g) fs tail) :
    reply n cap g = if tail = [] ∧ fs.length = n then
      some (fun i : Fin n => (fs.map Signed.integer)[i.val]?.getD 0) else none := by
  obtain ⟨words, flag⟩ := scan_result fr
  simp only [reply, words, flag, List.length_map]
  by_cases h : tail = [] <;> simp [h]

theorem reply_some_iff (pos : 0 < n) :
    reply n cap g = some z ↔ ∃ fs : List Signed, Stores g (true :: pack fs) ∧
      (true :: pack fs).length ≤ cap ∧ fs.map Signed.integer = List.ofFn z := by
  obtain ⟨fs, tail, fr⟩ := Parse.split_exists (stream cap g)
  rw [reply_framed n fr]
  constructor
  · intro h
    split at h
    · next ok =>
      obtain ⟨gs, stored, fit, _⟩ := (framed_iff pos fr).mp ok
      have eq : pack fs = pack gs := by
        rw [← stream_eq stored fit]
        simpa [ok.1] using fr.wire.symm
      obtain rfl := Wire.pack_injective eq
      obtain rfl := Option.some.inj h
      refine ⟨fs, stored, fit, ?_⟩
      apply List.ext_getElem (by simp [ok.2])
      intro i hi _
      simp only [List.getElem_ofFn, List.getElem?_eq_getElem hi, Option.getD_some]
    · contradiction
  · rintro ⟨gs, stored, fit, words⟩
    have rank : gs.length = n := by simpa using congrArg List.length words
    obtain ⟨rfl, rfl⟩ := fr.unique (gs := gs) (ys := [])
      ⟨by rw [List.append_nil, stream_eq stored fit], Or.inl rfl⟩
    rw [ite_eq_left ⟨rfl, rank⟩, words]
    congr 1
    funext i
    simp

theorem reply_answer (pos : 0 < n) (stored : Stores g (Spec.answer z))
    (fit : (Spec.answer z).length ≤ cap) : reply n cap g = some z :=
  (reply_some_iff pos).mpr ⟨Parse.fields z, stored, fit, by rw [Parse.fields, integers_ofInt]⟩

/-- The parser's final registers and table after the physical rank test. -/
structure Result (n cap out d : ℕ) (g : Memory) (fs : List Signed) (tail : List Bool)
    (m : Memory) : Prop where
  parsed : Parse.Dynamic.Result d (out+2) (stream cap g) fs tail m
  positive : 0 < n
  expected : m 12 = ↑n
  destination : m 13 = ↑d
  gate : m 225 = 1 ↔ marked cap g = true
  flag : m 2 = if tail = [] ∧ fs.length = n then 1 else 0

namespace Result

variable (r : Result n cap out d g fs tail m)
include r

theorem reports : Tags.Reports (m 2) (Accepts n cap g) := by
  rw [Tags.Reports, r.flag, ← framed_iff r.positive r.parsed.split]
  split <;> simp_all [Tags.IsBit]

theorem observed : observe n d m = reply n cap g := by
  rw [observe, r.flag, reply_framed n r.parsed.split]
  by_cases ok : tail = [] ∧ fs.length = n
  · rw [ite_eq_left ok, ite_eq_left rfl, ite_eq_left ok]
    congr 1
    funext i
    have hi : i.val < fs.length := by rw [ok.2]; exact i.isLt
    rw [List.getElem?_eq_getElem (by simpa), Option.getD_some, List.getElem_map]
    exact (r.parsed.field i.val hi).1
  · simp [ok]

theorem answer (stored : Stores g (Spec.answer z)) (fit : (Spec.answer z).length ≤ cap) :
    m 2 = 1 ∧ m 9 = 1 ∧ m 11 = ↑n ∧ m 7 = ↑(d+n) ∧
      RSA.RAM.Lib.WordsAt m d (List.ofFn z) ∧ ∀ i : Fin n, m (d+i.val) = z i := by
  have split : Parse.Framing (stream cap g) (Parse.fields z) [] :=
    ⟨by rw [List.append_nil, ← Parse.payload_eq]; exact stream_eq stored fit, Or.inl rfl⟩
  obtain ⟨same, empty⟩ := r.parsed.split.unique split
  have size : fs.length = n := by rw [same, Parse.fields_length]
  have words := r.parsed.table
  rw [same, Parse.fields, integers_ofInt] at words
  refine ⟨r.flag.trans (ite_eq_left ⟨empty, size⟩), r.parsed.flag.trans (ite_eq_left empty),
    by rw [r.parsed.count, size], by rw [r.parsed.next, size], words, ?_⟩
  intro i
  simpa using RSA.RAM.Lib.Compose.wordsAt_get words i.val (by simp)

theorem accepted (ok : m 2 = 1) :
    m 225 = 1 ∧ m 9 = 1 ∧ m 11 = ↑n ∧ m 7 = ↑(d+n) ∧
      ∀ i : Fin n, bits (m (d+i.val)) < cap := by
  have good : tail = [] ∧ fs.length = n := by
    rw [r.flag] at ok
    split at ok <;> simp_all
  obtain ⟨gs, stored, fit, _⟩ := r.reports.2.mp ok
  have yes := marked_iff.mpr ⟨_, stored, fit⟩
  have short := (stream_spec yes).2
  refine ⟨r.gate.mpr yes, r.parsed.flag.trans (ite_eq_left good.1),
    by rw [r.parsed.count, good.2], by rw [r.parsed.next, good.2], ?_⟩
  intro i
  obtain ⟨_, width, le⟩ := r.parsed.field i.val (by rw [good.2]; exact i.isLt)
  exact (width.trans le).trans_lt short

end Result

#print axioms marked
#print axioms stream
#print axioms reply
#print axioms observe
#print axioms reply_some_iff
#print axioms Result.reports
#print axioms Result.observed
#print axioms Result.answer
#print axioms Result.accepted

end CVPRelease.Decode
