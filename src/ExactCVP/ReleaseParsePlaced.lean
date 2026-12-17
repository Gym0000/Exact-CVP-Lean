import ExactCVP.ReleaseParseRun

/-!
# Public placed calls

The entry reads the source address and length from memory. The field list,
tail and bounds are proof data. Callers can use the exact return state as
the next entry, including when the next piece of code is randomized.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State Memory run space bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (ctl lowered)
open RSA.RAM.Lib.Compose (writePrefix_mono)
open CVPBase CVPBase.Encoding
open CVPBase.IntegerStream (Slice)
open Spec (Coeff answer)

variable {P : Program} {s t : State} {a b L F j n : ℕ} {xs tail : List Bool}
  {fs : List Signed} {z : Coeff n}

/-- The entry block in the returned run, with its actual three-step law. -/
theorem Returned.entry (h : Returned P s a xs fs tail j t)
    (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length)
    (gap : 30 + fs.length ≤ a) (cap : a + xs.length ≤ F) :
    ∃ v, Visit (window F xs.length) initOps (Finset.Ico 6 9) P s v ∧
      IntegerStream.Stable (a + xs.length) 30 v.mem ∧ v.mem 1 = ↑a ∧
      3 ≤ j ∧ run P (j - 3) v = PMF.pure t := by
  obtain ⟨v, hit⟩ := (init_block ptr len (by omega) cap).visit live (init_at place)
  have val := init_values ptr len
  rw [← hit.mem] at val
  have le : 3 ≤ j := by rw [h.exact_steps]; unfold ticks; omega
  refine ⟨v, hit, val.1, val.2, le, ?_⟩
  rw [← Input.continue_run (show run P 3 s = PMF.pure v from hit.span.run), Nat.add_sub_of_le le]
  exact h.law

/-- The actual two-step text for any occurrence, including a zero store
into a dirty cell. The remaining run ends at the original return state. -/
theorem Returned.commit (h : Returned P s a xs fs tail j t)
    (place : At P s.pc (code s.pc)) (gap : 30 + fs.length ≤ a)
    (cap : a + xs.length ≤ F) {pre rest : List Signed} {f : Signed}
    (eq : fs = pre ++ f :: rest) :
    let k := 3 + offset pre f
    let d := 30 + pre.length
    k + 2 ≤ j ∧ ∃ u v, run P k s = PMF.pure u ∧
      Ready s.pc (a + (pack pre).length) d f u ∧
      Visit (window F xs.length) commitOps {7, d} P u v ∧
      v.mem d = f.integer ∧ v.mem 7 = ↑(d + 1) ∧
      run P (k + 2) s = PMF.pure v ∧ run P (j - (k + 2)) v = PMF.pure t := by
  intro k d
  obtain ⟨bound, u, before, ready⟩ := h.calls pre f rest eq
  have lo : 30 ≤ d := Nat.le_add_right ..
  have hi : d < F := by
    rw [eq, List.length_append, List.length_cons] at gap
    unfold d
    omega
  have fit : bits f.integer ≤ xs.length :=
    (IntegerStream.integer_width f).trans (h.result.split.width (by simp [eq]))
  obtain ⟨v, hit⟩ := (commit_block ready.dst ready.one ready.value lo hi fit).visit
    (P := P) ready.live (by rw [ready.pc]; exact commit_at place)
  have values := commit_values ready.dst ready.one ready.value lo
  rw [← hit.mem] at values
  have after : run P (k + 2) s = PMF.pure v := (Input.continue_run before 2).trans hit.span.run
  refine ⟨bound, u, v, before, ready, hit, values.1, values.2, after, ?_⟩
  rw [← Input.continue_run after, Nat.add_sub_of_le (show k + 2 ≤ j from bound)]
  exact h.law

/-- Arbitrary tagged slice, with no assumption on the shape of any field. -/
theorem placed_run (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length) (raw : Slice s.mem a xs)
    (gap : 30 + xs.length ≤ a) (cap : a + xs.length ≤ F) :
    ∃ fs tail j t, Returned P s a xs fs tail j t := by
  obtain ⟨fs, tail, fr⟩ := split_exists xs
  have := fr.count
  obtain ⟨j, t, h⟩ := framed_run place live ptr len raw (by omega) cap fr
  exact ⟨fs, tail, j, t, h⟩

/-- Total form with a literal length and 1/2 membership as the only
assumption about the source data. Includes the immediate continuation law. -/
theorem all_inputs (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (src : Source s.mem a L F) :
    let xs := read s.mem a L
    ∃ fs tail j t, Returned P s a xs fs tail j t ∧
      (t.mem 9 = 1 ↔ ∃ gs, xs = pack gs) ∧
      (t.mem 9 = 0 ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest) ∧
      t.mem 11 = ↑fs.length ∧ IntegerInput.observe t.mem = fs.map Signed.integer ∧
      WritePrefix P s j (writes L) ∧ SameOutside (writes L) s.mem t.mem ∧
      read t.mem a L = xs ∧ (∀ i, F ≤ i → t.mem i = s.mem i) ∧
      j ≤ 13 * L + 10 ∧ t.time ≤ s.time + budget s.pc F L ∧
      t.peak ≤ max s.peak (space s.mem) + 2 * budget s.pc F L ∧
      ∀ fuel, run P (j + fuel) s = run P fuel t := by
  intro xs
  have len : xs.length = L := read_length ..
  have cap : a + xs.length ≤ F := by rw [len]; exact src.cap
  have gap : 30 + xs.length ≤ a := by rw [len]; exact src.gap
  obtain ⟨fs, tail, j, t, h⟩ := placed_run place live src.ptr
    (show s.mem 0 = ↑xs.length by rw [len]; exact src.len) src.tags.slice gap cap
  have count := h.result.split.count
  have sub := writes_mono (show fs.length ≤ L by omega)
  have saved := slice_read h.result.source
  have b := h.bounds cap
  have ticks := h.duration
  rw [len] at saved b ticks
  exact ⟨fs, tail, j, t, h, h.result.status.1, h.result.status.2, h.result.count, h.read,
    writePrefix_mono h.pre sub, h.frame.mono sub, saved, h.bank cap (by omega),
    ticks, b.1, b.2, h.resume⟩

/-- A caller may supply a noncanonical complete prefix. Truncation never
commits a speculative value, even if the old destination is nonzero. -/
theorem truncated_run (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length) (raw : Slice s.mem a xs)
    (gap : 30 + xs.length ≤ a) (cap : a + xs.length ≤ F)
    (wire : xs = pack fs ++ tail) (bad : Truncated tail) :
    ∃ j t, Returned P s a xs fs tail j t ∧ t.mem 9 = 0 ∧ t.mem 11 = ↑fs.length ∧
      IntegerInput.observe t.mem = fs.map Signed.integer ∧
      t.mem 1 = ↑(a + (pack fs).length + tail.length / 2) ∧
      (∀ i, 30 + fs.length ≤ i → t.mem i = s.mem i) := by
  have fr : Framing xs fs tail := ⟨wire, Or.inr bad⟩
  have := fr.count
  obtain ⟨j, t, h⟩ := framed_run place live ptr len raw (by omega) cap fr
  obtain ⟨no, count, _, cur, _⟩ := h.result.rejected bad
  exact ⟨j, t, h, no, count, h.read, cur, h.untouched⟩

/-- Only the payload is passed to the parser. The caller already consumed
the true marker of the public success reply. -/
def payload (z : Coeff n) : List Bool := (answer z).tail

def fields (z : Coeff n) : List Signed := (List.ofFn z).map Signed.ofInt

theorem payload_eq (z : Coeff n) : payload z = pack (fields z) := rfl

@[simp] theorem fields_length (z : Coeff n) : (fields z).length = n := by simp [fields]

theorem payload_length (z : Coeff n) :
    (payload z).length = ∑ i, (2 * (z i).natAbs.size + 2) := by
  have len := Wire.answer_length z
  change (payload z).length + 1 = _ at len
  omega

theorem rank_le (z : Coeff n) : 2 * n ≤ (payload z).length := by
  simpa only [payload_eq, fields_length] using count_le (fields z)

/-- Coefficients and widths are indexed in occurrence order, including
repeated values. Width is that of the word in memory, not a second array. -/
structure Coefficients (z : Coeff n) (m : Memory) : Prop where
  success : m 9 = 1
  count : m 11 = ↑n
  next : m 7 = ↑(30 + n)
  observed : IntegerInput.observe m = List.ofFn z
  words : RSA.RAM.Lib.WordsAt m 30 (List.ofFn z)
  value : ∀ i : Fin n, m (30 + i.val) = z i
  width : ∀ i : Fin n, bits (m (30 + i.val)) = (Signed.ofInt (z i)).digits.length
  total : (∑ i : Fin n, (2 * bits (m (30 + i.val)) + 2)) = (payload z).length

theorem Returned.coefficients (h : Returned P s a (payload z) (fields z) [] j t) :
    Coefficients z t.mem := by
  have obs := h.read
  have table := h.result.table
  rw [fields, integers_ofInt] at obs table
  have value (i : Fin n) : t.mem (30 + i.val) = z i := by
    simpa using RSA.RAM.Lib.Compose.wordsAt_get table i.val (by simp)
  refine ⟨h.result.exit.flag, by simpa using h.result.count,
    by simpa using h.result.exit.out, obs, table, value, ?_, ?_⟩
  · intro i
    rw [value, Signed.digits_length]
    rfl
  · rw [payload_length]
    apply Finset.sum_congr rfl
    intro i _
    rw [value]
    rfl

/-- Success for every canonical answer, also when no payload bits remain. -/
theorem answer_placed (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑(payload z).length)
    (raw : Slice s.mem a (payload z)) (gap : 30 + (payload z).length ≤ a)
    (cap : a + (payload z).length ≤ F) :
    ∃ j t, Returned P s a (payload z) (fields z) [] j t ∧ Coefficients z t.mem ∧
      t.mem 1 = ↑(a + (payload z).length) ∧ SameOutside (writes n) s.mem t.mem := by
  have := rank_le z
  have fr : Framing (payload z) (fields z) [] :=
    ⟨by rw [List.append_nil, payload_eq], Or.inl rfl⟩
  obtain ⟨j, t, h⟩ := framed_run place live ptr len raw
    (by rw [fields_length]; omega) cap fr
  exact ⟨j, t, h, h.coefficients, by simpa using h.result.exit.cursor,
    by simpa using h.frame⟩

/-- The same theorem starting with an actual contiguous tagged answer at b.
The marker is skipped by the supplied registers and survives in memory. -/
theorem answer_after_marker (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑(b + 1)) (len : s.mem 0 = ↑(payload z).length)
    (raw : Slice s.mem b (answer z)) (gap : 30 + (payload z).length ≤ b + 1)
    (cap : b + (answer z).length ≤ F) :
    ∃ j t, Returned P s (b + 1) (payload z) (fields z) [] j t ∧
      Coefficients z t.mem ∧ t.mem b = 2 ∧ Slice t.mem b (answer z) := by
  have body : Slice s.mem (b + 1) (payload z) := IntegerStream.Slice.drop (xs := [true]) raw
  change b + ((payload z).length + 1) ≤ F at cap
  obtain ⟨j, t, h, out, _, frame⟩ := answer_placed place live ptr len body gap
    (by omega : b + 1 + (payload z).length ≤ F)
  have keep (i : ℕ) : t.mem (b + i) = s.mem (b + i) := by
    have := rank_le z
    apply frame
    rw [mem_writes]
    omega
  have tag : s.mem b = 2 := raw 0 (by simp [answer])
  exact ⟨j, t, h, out, (keep 0).trans tag, fun i hi => (keep i).trans (raw i hi)⟩

end CVPRelease.Parse

#print axioms CVPRelease.Parse.Returned.entry
#print axioms CVPRelease.Parse.Returned.commit
#print axioms CVPRelease.Parse.all_inputs
#print axioms CVPRelease.Parse.truncated_run
#print axioms CVPRelease.Parse.answer_placed
#print axioms CVPRelease.Parse.answer_after_marker
