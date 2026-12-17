import ExactCVP.ReleaseGroupBuildPrepared

/-! # Raw list interface with row-major words and interleaved ID pairs -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open Spec (Coeff)
open GroupSlice (encodeIDs decode)

variable {x : Sources} {m n u w : ℕ} {s : Memory} {C : Twice.Cleared m n}
  {h : Coeff n} {xs ys : List (Coeff n)} {ps : List (Fin xs.length × Fin xs.length)}
  {P : Program} {t : State}

/-- The caller supplies lists of coefficients and a list of ordered ID
pairs. No sentinel or per-row length is stored in the payload. -/
structure Lists (x : Sources) (C : Twice.Cleared m n) (xs ys : List (Coeff n)) (h : Coeff n)
    (ps : List (Fin xs.length × Fin xs.length)) (s : Memory) : Prop where
  ports : Ports x xs.length ps.length ys.length m n s
  matrix : WordsAt s x.matrix (zm (Matrix.of C.matrix))
  first : WordsAt s x.first (List.ofFn C.first)
  second : WordsAt s x.second (List.ofFn C.second)
  rows : WordsAt s x.rows (xs.flatMap List.ofFn)
  other : WordsAt s x.other (ys.flatMap List.ofFn)
  shift : WordsAt s x.shift (List.ofFn h)
  ids : WordsAt s x.ids (encodeIDs ps)

theorem list_words (xs : List (Coeff n)) :
    zm (Matrix.of xs.get) = xs.flatMap List.ofFn := by
  change (List.ofFn (List.ofFn ∘ xs.get)).flatten = _
  rw [← List.map_ofFn, List.ofFn_get, List.flatMap_def]

theorem id_words (ps : List (Fin u × Fin u)) :
    zm (Matrix.of (LabelMaterial.idTable ps.get)) = encodeIDs ps := by
  let pair := fun p : Fin u × Fin u => [(p.1.val : ℤ), (p.2.val : ℤ)]
  have eq : (fun i => List.ofFn (LabelMaterial.idTable ps.get i)) = pair ∘ ps.get := by
    funext i
    simp [List.ofFn_succ, LabelMaterial.idTable, pair]
  change (List.ofFn (fun i => List.ofFn (LabelMaterial.idTable ps.get i))).flatten =
    ps.flatMap pair
  rw [eq, ← List.map_ofFn, List.ofFn_get, List.flatMap_def]

theorem lists_iff : Lists x C xs ys h ps s ↔ Entry x C xs.get ys.get h ps.get s := by
  rw [← packed_iff]
  constructor
  · intro e
    refine ⟨e.ports, e.matrix, e.first, e.second, ?_, ?_, e.shift, ?_⟩
    · rw [list_words]; exact e.rows
    · rw [list_words]; exact e.other
    · rw [id_words]; exact e.ids
  · intro e
    refine ⟨e.ports, e.matrix, e.first, e.second, ?_, ?_, e.shift, ?_⟩
    · rw [← list_words]; exact e.rows
    · rw [← list_words]; exact e.other
    · rw [← id_words]; exact e.ids

theorem list_records (xs : List (Coeff n)) (ps : List (Fin xs.length × Fin xs.length)) :
    records xs.get ps.get = ps.map (decode xs.get) := by
  rw [records, ← List.map_ofFn, List.ofFn_get]

/-- Direct execution and original list preservation at every prefix. -/
theorem lists_placed (b : Space x xs.length ps.length ys.length m n)
    (d : Lists x C xs ys h ps t.mem) (a : Bounds w C xs.get ys.get h)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let l := plan x ps.length ys.length m n
    let raw := ps.map (decode xs.get)
    ∃ y k, Execution P t y k w x C xs.get ys.get h ps.get ∧
      GroupOrder.Handoff l.sorted l.tab l.desc raw
        (packed xs.get ps.get ∘ Fin.cast (List.length_map (decode xs.get))) y.mem ∧
      ∀ i ≤ k, ∀ v ∈ (run P i t).support, Lists x C xs ys h ps v.mem := by
  obtain ⟨y, k, ex⟩ := build_placed b (lists_iff.mp d) a live code
  exact ⟨y, k, ex, ex.output.handoff_for (list_records xs ps) (List.length_map _),
    fun i hi v hv => lists_iff.mpr (ex.inputs i hi v hv).1⟩

#print axioms list_words
#print axioms id_words
#print axioms lists_iff
#print axioms list_records
#print axioms lists_placed

end CVPRelease.GroupBuild
