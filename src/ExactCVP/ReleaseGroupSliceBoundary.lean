import ExactCVP.ReleaseGroupSliceFeed

/-! # Empty raw input, zero dimension and aliasing examples -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {B : Bases} {r g j c a : ℕ} {s : Memory}
  {is : List (Fin r)} {D : IntTable r 2}

theorem no_valid_empty (h : Valid B 0 g j s) : False := no_slice_empty h.slice

/-- The two coordinate passes still pay for their ID reads and loop exits.
Only the ID output region can change in high memory. -/
theorem zero_dim_run (l : Layout W B r g 0 c) (room : is.length ≤ c)
    (args : Args B r 0 j s) (h : Slice B g j a is s) (pairs : Edge.TableAt s B.pairs D)
    (fit : Edge.FitsTable (W.env 0).width D) :
    Runs W groupSlice s (38 + is.length*61) (writes B is.length 0)
      (fun v => v 22 = (is.length : ℤ) ∧ v 216 = (a : ℤ) ∧
        DistinctRows.Materialized v B.outIDs (is.map D) ∧
        ∀ i, 256 < i → i ∉ rg B.outIDs (is.length*2) → v i = s i) := by
  let empty : IntTable r 0 := fun _ => Fin.elim0
  have tables : Tables B empty empty D s :=
    ⟨fun _ e => Fin.elim0 e, fun _ e => Fin.elim0 e, pairs⟩
  have path := groupSlice_run l room args tables h
    ⟨fun _ e => Fin.elim0 e, fun _ e => Fin.elim0 e, fit⟩
  rw [ticks_eq, Nat.mul_zero, Nat.zero_add] at path
  apply path.result
  intro v _ post
  exact ⟨post.count, post.start, post.pairs,
    fun i hi miss => post.saved.caller i hi (by simpa [outputs] using miss)⟩

namespace Boundary

/-- Test setup only. The argument bank leaves 22, 215 and 216 arbitrary. -/
noncomputable def arguments (B : Bases) (r m j : ℕ) (s : Memory) : Memory :=
  let x := (((s.update 201 B.sorted).update 204 B.desc).update 209 j).update 210 m
  let y := (((x.update 221 r).update 224 B.pairs).update 229 B.mid).update 230 B.delta
  ((y.update 231 B.outW).update 232 B.outZ).update 233 B.outIDs

theorem args_at (B : Bases) (r m j : ℕ) (s : Memory) :
    Args B r m j (arguments B r m j s) := by
  constructor <;> simp [arguments, Finsupp.update_apply]

theorem args_high {i : ℕ} (B : Bases) (r m j : ℕ) (s : Memory) (lo : 256 < i) :
    arguments B r m j s i = s i := by
  have ne (a : ℕ) (ha : a ≤ 256) : i ≠ a := by omega
  simp [arguments, Finsupp.update_apply, ne]

def tiny := adjacent 258 1 1 0 1

noncomputable def singleton (s : Memory) : Memory :=
  let ids := (s.update 258 0).update 259 3
  arguments tiny 1 0 0 (((ids.update 260 0).update 261 0).update 262 1)

/-- Index zero, raw ID zero and offset zero. Both empty coordinate
destinations coincide with the ID destination. Its last word is at 264,
immediately below the exclusive limit. -/
theorem singleton_run (s : Memory) :
    Runs (meter 265 0) groupSlice (singleton s) 99 (writes tiny 1 0)
      (fun v => v 22 = 1 ∧ v 216 = 0 ∧ v 204 = 261 ∧ WordsAt v 263 [0,3] ∧
        v 265 = s 265 ∧ v 257 = s 257 ∧ WordsAt v 258 [0,3,0,0,1]) := by
  have lay : Layout (meter 265 0) tiny 1 1 0 1 :=
    Layout.adjacent_layout (by decide) (by decide)
  have sl : Slice tiny 1 0 0 ([0] : List (Fin 1)) (singleton s) := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, Radix.ids_iff.mp ?_⟩
    · simp [singleton, tiny, adjacent, arguments, Finsupp.update_apply]
    · simp [singleton, tiny, adjacent, arguments, Finsupp.update_apply]
    · intro i hi
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst i
      simp [singleton, tiny, adjacent, arguments, Finsupp.update_apply]
  let D : IntTable 1 2 := ![![0,3]]
  have tables : Tables tiny (0 : IntTable 1 0) 0 D (singleton s) := by
    refine ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, ?_⟩
    intro i e
    fin_cases i
    fin_cases e <;>
      simp [singleton, tiny, adjacent, arguments, Finsupp.update_apply, D]
  have fit : Fits ((meter 265 0).env 0).width (0 : IntTable 1 0) 0 D := by
    refine ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, ?_⟩
    change ∀ i e, bits (D i e) ≤ _
    decide
  apply (groupSlice_run lay (by decide) (args_at ..) tables sl fit).result
  intro v _ post
  have saved (i : ℕ) (hi : 257 ≤ i) (no : i < 263 ∨ 265 ≤ i) :
      v i = singleton s i := by
    apply post.saved.caller i (by omega)
    simp only [outputs, tiny, adjacent, Finset.mem_union, mem_rg, List.length_cons, List.length_nil]
    omega
  refine ⟨post.count, post.start, post.args.desc, ?_, ?_, ?_, ?_⟩
  · rw [wordsAt_cons, wordsAt_cons]
    exact ⟨post.pairs.table ⟨0, by simp⟩ 0, post.pairs.table ⟨0, by simp⟩ 1, wordsAt_nil _ _⟩
  · rw [saved _ (by decide) (by decide)]
    simp [singleton, arguments, Finsupp.update_apply]
  · rw [saved _ (by decide) (by decide)]
    simp [singleton, arguments, Finsupp.update_apply]
  · intro i
    fin_cases i <;> rw [saved _ (by decide) (by decide)] <;>
      simp [singleton, arguments, Finsupp.update_apply]

/-- W and Z use exactly the same source cells. Two identical signed rows
carry different source IDs, and the first chronological group starts at one. -/
def aliasBases : Bases := ⟨258,258,261,267,270,274,277,280⟩
def signed : IntTable 3 1 := ![![-5], ![-5], ![8]]
def payloads : IntTable 3 2 := ![![0,2], ![1,3], ![2,2]]

noncomputable def aliasEntry (s : Memory) : Memory :=
  let x := ((s.update 258 (-5)).update 259 (-5)).update 260 8
  let p := ((x.update 261 0).update 262 2).update 263 1
  let q := ((p.update 264 3).update 265 2).update 266 2
  let y := ((q.update 267 2).update 268 0).update 269 1
  arguments aliasBases 3 1 0 ((((y.update 270 1).update 271 2).update 272 0).update 273 1)

theorem alias_layout : Layout (meter 286 4) aliasBases 3 2 1 3 := by
  refine ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,?_,?_,?_,?_⟩ <;>
    simp only [Finset.disjoint_left, sources, outputs, Finset.mem_union, mem_rg, aliasBases] <;>
    intros <;> omega

theorem alias_tables (s : Memory) : Tables aliasBases signed signed payloads (aliasEntry s) := by
  have w : Edge.TableAt (aliasEntry s) 258 signed := by
    intro i e
    fin_cases i <;> fin_cases e <;>
      simp [signed, aliasEntry, arguments, Finsupp.update_apply]
  refine ⟨w, w, ?_⟩
  intro i e
  fin_cases i <;> fin_cases e <;>
    simp [payloads, aliasEntry, arguments, aliasBases, Finsupp.update_apply]

theorem alias_slice (s : Memory) : Slice aliasBases 2 0 1 ([0,1] : List (Fin 3)) (aliasEntry s) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, Radix.ids_iff.mp ?_⟩
  · simp [aliasEntry, arguments, aliasBases, Finsupp.update_apply]
  · simp [aliasEntry, arguments, aliasBases, Finsupp.update_apply]
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> simp [aliasEntry, arguments, aliasBases, Finsupp.update_apply]

theorem alias_run (s : Memory) :
    Runs (meter 286 4) groupSlice (aliasEntry s) 192 (writes aliasBases 2 1)
      (fun v => v 22 = 2 ∧ v 216 = 1 ∧ WordsAt v 274 [-5,-5] ∧ WordsAt v 277 [-5,-5] ∧
        WordsAt v 280 [0,2,1,3] ∧ v 276 = s 276 ∧ v 279 = s 279 ∧
        v 284 = s 284 ∧ v 285 = s 285 ∧
        ∀ i, 258 ≤ i → i < 274 → v i = aliasEntry s i) := by
  have fit : Fits ((meter 286 4).env 0).width signed signed payloads := by
    constructor <;> intro i e <;> fin_cases i <;> fin_cases e <;> decide
  apply (groupSlice_run alias_layout (by decide) (args_at ..)
    (alias_tables s) (alias_slice s) fit).result
  intro v _ post
  have keep (i : ℕ) (hi : i = 276 ∨ i = 279 ∨ 284 ≤ i) : v i = s i := by
    have ne (a : ℕ) (ha : a ≤ 273) : i ≠ a := by omega
    apply (post.saved.caller i (by omega) ?_).trans
    · simp [arguments, Finsupp.update_apply, ne]
    · simp only [outputs, aliasBases, Finset.mem_union, mem_rg, List.length_cons, List.length_nil]
      omega
  refine ⟨post.count, post.start, post.mid.words, post.delta.words, post.pairs.words,
    keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), ?_⟩
  intro i lo hi
  apply post.saved.caller i (by omega)
  simp only [outputs, aliasBases, Finset.mem_union, mem_rg, List.length_cons, List.length_nil]
  omega

#print axioms singleton_run
#print axioms alias_run

end Boundary

#print axioms no_valid_empty
#print axioms zero_dim_run

end CVPRelease.GroupSlice
