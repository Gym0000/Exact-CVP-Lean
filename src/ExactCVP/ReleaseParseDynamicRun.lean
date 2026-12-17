import ExactCVP.ReleaseParseArms

/-!
# A single Runs certificate for the whole parser

The loop invariant identifies the consumed prefix in the original source,
keeps the untouched tags, and describes the committed output and pending
field. The remaining length is a real countdown register. Every branch,
transfer, indirect read and store is included in the costs.
-/

namespace CVPRelease.Parse.Dynamic

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose
open CVPBase.Encoding
open CVPBase.IntegerStream (Slice)

variable {m v : Memory} {d a L F N j : ℕ} {xs tail : List Bool} {fs : List Signed}

private theorem small_start (xs : List Bool) : Small xs.length (xs.foldl push start) := by
  simpa only [Nat.zero_add] using fold_small xs (i := 0) (q := start) ⟨le_rfl, le_rfl, le_rfl⟩

/-- Exact number of stores performed in the full scan. -/
def stores (xs : List Bool) := (xs.foldl push start).out.length

theorem stores_le (xs : List Bool) : stores xs ≤ xs.length := (small_start xs).length

private def Loop (d a : ℕ) (xs : List Bool) (j : ℕ) (m : Memory) : Prop :=
  m 0 = ↑j ∧ Slice m a xs ∧ ∃ pre rest, xs = pre ++ rest ∧ rest.length = j ∧
    m 1 = ↑(a + pre.length) ∧ Holds d (pre.foldl push start) m

private theorem loop_control (layout : Layout d a xs.length F) (h : Loop d a xs j m) :
    Loop d a xs j (m.update ctl 1) := by
  obtain ⟨len, raw, pre, rest, eq, size, ptr, data⟩ := h
  have frame := (SameOutside.refl (domain d (stores xs)) m).update (domain_ctrl ..) 1
  exact ⟨by simp [Finsupp.update_apply, show ctl = 256 from rfl, len],
    layout.keep (stores_le xs) raw rfl frame, pre, rest, eq, size,
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, ptr], data.control layout.dst⟩

private theorem loop_round (layout : Layout d a xs.length F) (h : Loop d a xs (j + 1) m) :
    Runs (window F xs.length) body m 19 (domain d (stores xs)) (Loop d a xs j) := by
  obtain ⟨len, raw, pre, rest, eq, size, ptr, data⟩ := h
  cases rest with
  | nil => simp at size
  | cons b bs =>
    have bslen : bs.length = j := Nat.succ.inj size
    have length : xs.length = pre.length + (bs.length + 1) := by rw [eq]; simp
    have tag : m (a + pre.length) = if b then 2 else 1 := by
      have arr : Slice m a (pre ++ b :: bs) := eq ▸ raw
      exact arr.drop 0 (by simp)
    have hi : a + pre.length < F := by have := layout.input; omega
    have count : m 0 = ↑(bs.length + 1) := by rw [bslen]; exact len
    have scan := get_run layout hi (by omega : bs.length + 1 ≤ xs.length)
      data.unit ptr count (b := b) tag
    have fit : (push (pre.foldl push start) b).out.length ≤ stores xs := by
      rw [stores, eq, List.foldl_append, List.foldl_cons]
      exact out_mono _ _
    have small := small_start pre
    have bound : pre.length < xs.length := by omega
    have sub : Finset.range 3 ∪ arms d (stores xs) ⊆ domain d (stores xs) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_range, mem_arms, mem_domain] at *
      omega
    have next : Runs (window F xs.length) body m (4 + 15)
        (Finset.range 3 ∪ arms d (stores xs))
        (fun v => v 0 = ↑j ∧ v 1 = ↑(a + (pre ++ [b]).length) ∧
          Holds d ((pre ++ [b]).foldl push start) v) := by
      refine scan.seq ?_
      rintro u fr ⟨bit, next, remaining⟩
      have arm := dispatch_run layout (data.get_frame layout.dst fr) bit small bound fit
        (stores_le xs)
      apply arm.result
      intro v keep hv
      have lo := layout.dst
      refine ⟨(keep _ (by rw [mem_arms]; omega)).trans (by rw [remaining, bslen]),
        (keep _ (by rw [mem_arms]; omega)).trans ?_, ?_⟩
      · simpa [Nat.add_assoc] using next
      · simpa [List.foldl_append] using hv
    refine next.mono sub le_rfl ?_
    rintro v fr ⟨remaining, cursor, values⟩
    exact ⟨remaining, layout.keep (stores_le xs) raw rfl (fr.mono sub),
      pre ++ [b], bs, by simpa, bslen, cursor, values⟩

/-- All observations refer to the same exit memory, including when L is zero. -/
structure Result (d a : ℕ) (xs : List Bool) (fs : List Signed) (tail : List Bool)
    (m : Memory) : Prop where
  split : Framing xs fs tail
  source : Slice m a xs
  remaining : m 0 = 0
  endPos : m 1 = ↑(a + xs.length)
  next : m 7 = ↑(d + fs.length)
  flag : m 9 = if tail = [] then 1 else 0
  count : m 11 = ↑fs.length
  table : WordsAt m d (fs.map Signed.integer)

private theorem loop_result (h : Loop d a xs 0 m) (fr : Framing xs fs tail) :
    Result d a xs fs tail m := by
  obtain ⟨len, raw, pre, rest, eq, size, ptr, data⟩ := h
  have empty := List.eq_nil_of_length_eq_zero size
  rw [empty, List.append_nil] at eq
  subst pre
  obtain ⟨out, done⟩ := scan_result fr
  refine ⟨fr, raw, len, ptr, ?_, data.flag.trans done, ?_, ?_⟩
  · simpa only [out, List.length_map] using data.dst
  · simpa only [out, List.length_map] using data.count
  · rw [← out]
    exact data.table

/-- A complete structured implementation. Six initial instructions, at
most nineteen body instructions and three control steps per consumed bit,
and three instructions to leave the loop. The footprint depends only on
the complete records and includes the real compiler control cell. -/
theorem runs (layout : Layout d a xs.length F) (ptr : m 1 = ↑a) (len : m 0 = ↑xs.length)
    (dst : m 7 = ↑d) (raw : Slice m a xs) (fr : Framing xs fs tail) :
    Runs (window F xs.length) text m (22 * xs.length + 9) (domain d fs.length)
      (Result d a xs fs tail) := by
  have count : stores xs = fs.length := by
    rw [stores, (scan_result fr).1, List.length_map]
  rw [← count]
  have enter : Runs (window F xs.length) (block seedOps) m 6 (domain d (stores xs))
      (Loop d a xs xs.length) := by
    have sub : Finset.Ico 3 12 ⊆ domain d (stores xs) := by
      intro i hi
      simp at hi ⊢
      omega
    refine (seed_run layout dst).mono sub le_rfl ?_
    intro v frame data
    exact ⟨(frame _ (by simp)).trans len, layout.keep (stores_le xs) raw rfl (frame.mono sub),
      [], xs, rfl, rfl, (frame _ (by simp)).trans ptr, data⟩
  rw [show 22 * xs.length + 9 = 6 + (xs.length * (19 + 3) + 3) by omega]
  refine enter.seq_same ?_
  intro u _ startLoop
  have hi : xs.length ≤ (window F xs.length).hi := (Nat.le_add_left ..).trans layout.input
  have path := Runs.countdown (r := ⟨0, by decide⟩) (body := body) (ticks := 19)
    (I := Loop d a xs) layout.room (domain_ctrl ..) hi startLoop
    (fun _ _ h => h.1) (fun _ _ h => loop_control layout h)
    (fun _ _ _ h => loop_round layout h)
  exact path.result fun _ _ h => loop_result h fr

theorem Result.status (r : Result d a xs fs tail m) :
    (m 9 = 1 ↔ ∃ gs, xs = pack gs) ∧
    (m 9 = 0 ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest) := by
  rw [r.flag, ← r.split.complete_iff, ← r.split.incomplete_iff]
  by_cases h : tail = [] <;> simp [h]

theorem Result.field (r : Result d a xs fs tail m) (i : ℕ) (hi : i < fs.length) :
    m (d + i) = fs[i].integer ∧ bits (m (d + i)) ≤ fs[i].digits.length ∧
      fs[i].digits.length ≤ xs.length := by
  have word := wordsAt_get r.table i (by simpa)
  rw [List.getElem_map] at word
  rw [word]
  exact ⟨rfl, CVPBase.IntegerStream.integer_width _, r.split.width (List.getElem_mem _)⟩

/-- No caller-supplied framing, even for the write restriction. -/
theorem tagged_runs (layout : Layout d a L F) (ptr : m 1 = ↑a) (len : m 0 = ↑L)
    (dst : m 7 = ↑d) (tags : Tagged m a L) :
    ∃ fs tail, Runs (window F L) text m (22 * L + 9) (domain d fs.length)
      (Result d a (read m a L) fs tail) := by
  obtain ⟨fs, tail, fr⟩ := split_exists (read m a L)
  have h := runs (xs := read m a L) (by simpa using layout : Layout d a _ F)
    ptr (by simpa using len) dst tags.slice fr
  rw [read_length] at h
  exact ⟨fs, tail, h⟩

end CVPRelease.Parse.Dynamic

#print axioms CVPRelease.Parse.Dynamic.runs
#print axioms CVPRelease.Parse.Dynamic.tagged_runs
#print axioms CVPRelease.Parse.Dynamic.Result.status
