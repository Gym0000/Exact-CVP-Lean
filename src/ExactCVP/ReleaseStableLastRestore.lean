import ExactCVP.ReleaseStableLastCompact

/-!
# Restoration after the distinct scan

The sorted stream becomes the exact mask of last positions. The shorter
stream is read in full and then rewritten in chronological order in its
own range.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u ids out : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {ys : List (Fin u)}
variable {before : Memory}

def restore : Text := .seq markAll compact

theorem restore_clean : coinFree (lowered restore) = true := coinFree_seq markAll_clean compact_clean

def restoreWrites (ids out u : ℕ) := Distinct.scanWrites ids u ∪ Distinct.scanWrites out u

theorem mem_restoreWrites {j : ℕ} : j ∈ restoreWrites ids out u ↔
    (20 ≤ j ∧ j < 30) ∨ j = 256 ∨ (ids ≤ j ∧ j < ids+u) ∨ (out ≤ j ∧ j < out+u) := by
  simp only [restoreWrites, Finset.mem_union, Distinct.mem_scanWrites]
  tauto

/-- Restoration is also useful independently of the sort. A list of at
most u IDs, even with repeated IDs, produces each present ID exactly once. -/
theorem restore_run (buf : Buffers w ids out u) (a : Args m ids out u)
    (len : ys.length ≤ u) (words : WordsAt m out (Radix.encode ys))
    (count : m 22 = (ys.length : ℤ)) :
    Runs w restore m (26*u+9*ys.length+15) (restoreWrites ids out u)
      (fun v => Marked ids out ys v ∧ Distinct.Buffer m out (inOrder ys) v) := by
  rw [show 26*u+9*ys.length+15 = 8*u+6+(9*ys.length+3)+(18*u+6) by omega]
  apply (markAll_run buf a len words count).seq
  rintro v fr ⟨zero, flags⟩
  have data : Marked ids out ys v := ⟨a.frame buf.work.high fr, flags⟩
  apply (compact_run buf data zero).result
  intro z fr' result
  exact ⟨data.frame buf fr', result.written, result.count, fun j hj hu =>
    (result.untouched j hj hu).trans (scan_other buf.dest.high buf.sep fr hu)⟩

/-- The returned ID and flag arrays, with the suffix framed against the
memory *before* the distinct scan. Register 22 gives the live length. -/
structure Output (before : Memory) (ids out : ℕ) (f : Fin u → ℕ) (s : Memory) : Prop where
  args : Args s ids out u
  flags : Flags ids (lastIDs f) s
  words : WordsAt s out (Radix.encode (lastIDs f))
  count : s 22 = ((lastIDs f).length : ℤ)
  untouched : ∀ j, (lastIDs f).length ≤ j → j < u → s (out+j) = before (out+j)

/-- A direct adapter from the physical Distinct interface. No key table,
bit width, sorted input array or pre-existing marks are needed here. -/
theorem restore_output_run (buf : Buffers w ids out u) (a : Args m ids out u)
    (h : Distinct.Output before out f (backward u) ys m) :
    Runs w restore m (26*u+9*(lastIDs f).length+15) (restoreWrites ids out u)
      (Output before ids out f) := by
  have perm := reverse_perm h.spec
  rw [perm.length_eq]
  apply (restore_run buf a h.bound h.words h.count).result
  rintro z _ ⟨data, result⟩
  rw [inOrder_eq h.spec] at result
  refine ⟨data.args, ?_, Radix.ids_iff.mp result.written, result.count, ?_⟩
  · intro i
    simpa only [perm.mem_iff] using data.flags i
  · intro j hj hu
    exact (result.untouched j hj hu).trans (h.untouched j (perm.length_eq ▸ hj) hu)

/-- Uniform post-pass bound when the caller budgets before knowing the count. -/
theorem restore_output_run_linear (buf : Buffers w ids out u) (a : Args m ids out u)
    (h : Distinct.Output before out f (backward u) ys m) :
    Runs w restore m (35*u+15) (restoreWrites ids out u) (Output before ids out f) := by
  have := lastIDs_length f
  exact (restore_output_run buf a h).mono (Finset.Subset.refl _) (by omega) (fun _ _ r => r)

theorem lastIDs_map_keys (f : Fin u → ℕ) :
    (lastIDs f).map f = ((List.finRange u).map f).dedup :=
  map_pwFilter f (· ≠ ·) (fun _ _ => Iff.rfl)

theorem lastIDs_card (f : Fin u → ℕ) :
    (lastIDs f).length = ((List.finRange u).map f).toFinset.card := by
  have card := List.toFinset_card_of_nodup (lastIDs_keys f)
  rw [List.length_map, lastIDs_map_keys] at card
  simpa using card.symm

theorem Output.count_eq_card (h : Output before ids out f s) :
    s 22 = (((List.finRange u).map f).toFinset.card : ℤ) := by
  rw [h.count, lastIDs_card]

theorem Output.read (h : Output before ids out f s) (j : Fin (lastIDs f).length) :
    s (out+j.val) = (((lastIDs f).get j).val : ℤ) :=
  (Radix.ids_iff.mpr h.words) j.val j.isLt

theorem Output.flag_eq_one (h : Output before ids out f s) (i : Fin u) :
    s (ids+i.val) = 1 ↔ ∀ j, i < j → f i ≠ f j := by
  rw [h.flags, ← mem_lastIDs]
  split <;> simp_all

/-- Each present key has one physical output slot, containing the greatest
original position of that key. -/
theorem Output.last_at (h : Output before ids out f s) {c : ℕ}
    (hc : c ∈ (List.finRange u).map f) :
    ∃! j : Fin (lastIDs f).length,
      f ((lastIDs f).get j) = c ∧ s (out+j.val) = (((lastIDs f).get j).val : ℤ) ∧
      ∀ i, f i = c → i ≤ (lastIDs f).get j := by
  have hit : c ∈ (lastIDs f).map f := by rw [lastIDs_map_keys, List.mem_dedup]; exact hc
  obtain ⟨i, hi, key⟩ := List.mem_map.mp hit
  have greatest (a : Fin u) (mem : a ∈ lastIDs f) (e : f a = c) :
      ∀ i, f i = c → i ≤ a := by
    intro j hj
    exact le_of_not_gt fun lt => (mem_lastIDs f a).mp mem j lt (e.trans hj.symm)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
  have best := greatest _ hi key
  refine ⟨j, ⟨key, h.read j, best⟩, ?_⟩
  rintro k ⟨hk, _, top⟩
  have strong := List.pairwise_iff_get.mp (lastIDs_strict f)
  rcases lt_trichotomy k j with lt | eq | gt
  · exact ((strong k j lt).not_ge (top _ key)).elim
  · exact eq
  · exact ((strong j k gt).not_ge (best _ hk)).elim

/-- The words of the returned array are themselves in strictly increasing order. -/
theorem Output.increasing (h : Output before ids out f s) (j k : Fin (lastIDs f).length)
    (lt : j < k) : s (out+j.val) < s (out+k.val) := by
  rw [h.read j, h.read k]
  exact Int.ofNat_lt.mpr (List.pairwise_iff_get.mp (lastIDs_strict f) j k lt)

end CVPRelease.StableLast
