import ExactCVP.ReleaseDistinctVisit

/-! A single forward pass over the physical ID array. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Distinct

variable {w : Window} {u src ids out k : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {p : Option ℕ} {i : Fin u}

/-- The read-only part of the scan's memory interface. -/
structure Source (src ids out : ℕ) (f : Fin u → ℕ) (xs : List (Fin u)) (s : Memory) : Prop where
  args : Args s src ids out u
  keys : KeysAt s src f
  words : WordsAt s ids (Radix.encode xs)

theorem Source.frame (h : Source src ids out f xs m) (lay : Layout w src ids out f)
    (len : xs.length = u) (fr : SameOutside (scanWrites out u) m s) :
    Source src ids out f xs s := by
  have high := lay.high
  have reg (a : ℕ) (lo : 200 ≤ a) (hi : a ≤ 204) := fr a (by rw [mem_scanWrites]; omega)
  have read {q : ℕ} (sep : Radix.Separate w q out u) (j : ℕ) (hj : j < u) :
      s (q+j) = m (q+j) := by
    have low := sep.high
    have apartOut := sep.apartOut
    unfold apart at apartOut
    exact fr _ (by rw [mem_scanWrites]; omega)
  refine ⟨⟨(reg _ (by decide) (by decide)).trans h.args.source,
    (reg _ (by decide) (by decide)).trans h.args.stream,
    (reg _ (by decide) (by decide)).trans h.args.rows,
    (reg _ (by decide) (by decide)).trans h.args.dest⟩,
    fun i => (read lay.table _ i.isLt).trans (h.keys i), ?_⟩
  intro i
  exact (read lay.stream _ (by simpa [Radix.encode, len] using i.isLt)).trans (h.words i)

/-- The exact prefix is accompanied by its returned length and a frame for
the remainder of the reserved range. The specification refers to the list
supplied by the caller, which may precede the sort. -/
structure Output (before : Memory) (out : ℕ) (f : Fin u → ℕ)
    (original result : List (Fin u)) (s : Memory) : Prop where
  words : WordsAt s out (Radix.encode result)
  count : s 22 = (result.length : ℤ)
  bound : result.length ≤ u
  spec : FirstIDs f original result
  untouched : ∀ j, result.length ≤ j → j < u → s (out+j) = before (out+j)

structure Scanned (before : Memory) (src ids out : ℕ) (f : Fin u → ℕ)
    (xs : List (Fin u)) (s : Memory) : Prop where
  saved : Source src ids out f xs s
  output : Output before out f xs (representatives f xs) s

theorem take_step (hk : k < xs.length) : xs.take (k+1) = xs.take k ++ [xs[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

/-- A fixed text, with an upper bound of 23 instructions per row and nine
instructions for initialization and the final exit. No sorted copy is made. -/
theorem scan_run (lay : Layout w src ids out f) (args : Args m src ids out u)
    (keys : KeysAt m src f) (len : xs.length = u) (input : WordsAt m ids (Radix.encode xs))
    (ordered : xs.Pairwise (fun a b => f a ≤ f b)) :
    Runs w scan m (23*u+9) (scanWrites out u) (Scanned m src ids out f xs) := by
  let I (j : ℕ) (s : Memory) :=
    Source src ids out f xs s ∧
    Cursor m out (collect f none (xs.take j)) (previous f none (xs.take j)) s
  have source : Source src ids out f xs m := ⟨args, keys, input⟩
  have high := lay.high
  have sub : ({22,26,29} : Finset ℕ) ⊆ scanWrites out u := by
    simp [Finset.insert_subset_iff, mem_scanWrites]
  have init : Runs w (block initOps) m 3 (scanWrites out u) (I 0) := by
    refine (init_run lay.room).mono sub le_rfl ?_
    rintro v fr ⟨zero, prev⟩
    refine ⟨source.frame lay len (fr.mono sub), ⟨?_, zero, ?_⟩, prev⟩
    · simp [Radix.IDs, collect]
    · intro j _ _
      exact fr _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have stable : ∀ j {v z}, SameOutside Radix.motion v z → I j v → I j z := by
    rintro j v z fr ⟨data, cursor⟩
    exact ⟨data.frame lay len (fr.mono Finset.subset_union_left), cursor.keep high fr⟩
  have step : ∀ j, j < u → ∀ v, v 20 = (j : ℤ) → v 23 = 1 → I j v →
      Runs w visit v 18 (Radix.inner out u) (I (j+1)) := by
    rintro j hj v idx unit ⟨data, cursor⟩
    have lt : j < xs.length := by omega
    have partialOrder := ordered.sublist (List.take_sublist (j+1) xs)
    rw [take_step lt] at partialOrder
    have space : (collect f none (xs.take j)).length < u := by
      apply (collect_sublist _ _ _).length_le.trans_lt
      rw [List.length_take]
      omega
    have run := visit_run lay data.args data.keys hj idx ((Radix.ids_iff.mpr data.words) j lt)
      unit space (fun _ e => previous_le partialOrder e) cursor
    apply run.result
    intro z fr result
    refine ⟨data.frame lay len (fr.mono Finset.subset_union_right), ?_⟩
    rw [take_step lt, collect_snoc, previous_snoc]
    exact result
  rw [show 23*u+9 = 3+(3+(u*((18+2)+3)+3)) by omega]
  apply init.seq_same
  intro v _ hv
  apply (Radix.sweep_run I lay.room lay.count high hv.1.args.rows hv stable step).result
  rintro z _ ⟨data, cursor⟩
  rw [List.take_of_length_le len.le] at cursor
  have spec := representatives_spec ordered
  exact ⟨data, Radix.ids_iff.mp cursor.1.written, cursor.1.count,
    spec.count.trans_eq len, spec, cursor.1.untouched⟩

theorem Output.count_eq_card (h : Output m out f xs ys s) :
    s 22 = ((xs.map f).toFinset.card : ℤ) := by
  rw [h.count, h.spec.card]

/-- The unique output slot for a present key contains the ID at its first
position in the original list. Positions are measured before radix sorting. -/
theorem Output.first_at (h : Output m out f xs ys s) {c : ℕ} (hc : c ∈ xs.map f) :
    ∃! j : Fin ys.length, f (ys.get j) = c ∧
      s (out+j.val) = ((ys.get j).val : ℤ) ∧
      ∃ left right, xs = left ++ ys.get j :: right ∧ ∀ i ∈ left, f i ≠ c := by
  obtain ⟨i, left, right, e, hit, earlier, one⟩ := h.spec.once hc
  have mem : i ∈ ys.filter (fun j => f j == c) := by simp [one]
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp mem).1
  refine ⟨j, ⟨hit, (Radix.ids_iff.mpr h.words) j.val j.isLt, left, right, e, earlier⟩, ?_⟩
  rintro k ⟨key, _⟩
  have strict := List.pairwise_iff_get.mp h.spec.strict
  rcases lt_trichotomy k j with lt | eq | gt
  · exact False.elim ((strict k j lt).ne (key.trans hit.symm))
  · exact eq
  · exact False.elim ((strict j k gt).ne (hit.trans key.symm))

end CVPRelease.Distinct
