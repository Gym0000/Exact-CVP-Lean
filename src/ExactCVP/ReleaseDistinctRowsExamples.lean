import ExactCVP.ReleaseDistinctRowsBoundary

/-! # Concrete signed executions and checks of physical output words -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → bitCount
open Split (IntTable)


/-- Unroll the rectangular representation into one contiguous word stream. -/
theorem Materialized.words {m : Mem} {dst p : ℕ} {xs : List (Fin p → ℤ)}
    (h : Materialized m dst xs) :
    WordsAt m dst (List.ofFn (fun k : Fin (xs.length*p) => xs.get k.divNat k.modNat)) :=
  Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp h.table)

namespace Boundary

def window : Window := ⟨258, 300, 8, by decide⟩

/-- Rows 1 and 3 coincide, as do rows 2 and 5. The position of row
4 distinguishes first-occurrence order from last-occurrence order. -/
def sample : IntTable 6 2 :=
  ![![2,-1], ![-3,1], ![2,1], ![-3,1], ![2,0], ![2,1]]

theorem sample_chosen : chosen 2 sample = [0,3,4,5] := by decide

theorem sample_fits : Edge.FitsTable 2 sample := by
  change ∀ i j, bitCount (sample i j) ≤ 2
  decide

/-- Test fixture. Install only the signed input and the eight arguments.
The old scratch registers and every high workspace word come from m. -/
noncomputable def install (m : Mem) : Mem :=
  let a := (((m.update 258 2).update 259 (-1)).update 260 (-3)).update 261 1
  let b := (((a.update 262 2).update 263 1).update 264 (-3)).update 265 1
  let c := (((b.update 266 2).update 267 0).update 268 2).update 269 1
  let d := (((c.update 210 258).update 211 6).update 212 2).update 213 2
  (((d.update 214 270).update 215 276).update 216 282).update 217 288

theorem sample_input (m : Mem) : Input (adjacent 258 6 2) 2 sample (install m) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  all_goals try solve | simp [adjacent, install, Finsupp.update_apply]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adjacent, install, Finsupp.update_apply, sample]

theorem installed_high (m : Mem) (a : ℕ) (ha : 270 ≤ a) : install m a = m a := by
  have ne (i : ℕ) (hi : i < 270) : a ≠ i := by omega
  simp [install, Finsupp.update_apply, ne]

/-- A fully dirty-background run. The ID and payload tails are framed
against m itself, and the observation includes both negative coordinates. -/
theorem sample_run (m : Mem) :
    Runs window distinctRows (install m) 3285 (writes (adjacent 258 6 2) 6 4 2)
      (fun v => v 22 = 4 ∧ WordsAt v 282 [0,3,4,5] ∧
        WordsAt v 288 [2,-1,-3,1,2,0,2,1] ∧
        (∀ j, 4 ≤ j → j < 6 → v (282+j) = m (282+j)) ∧
        (∀ j, 8 ≤ j → j < 12 → v (288+j) = m (288+j)) ∧
        ∀ a, 220 ≤ a → a < 256 → v a = m a) := by
  have lay : Layout window (adjacent 258 6 2) 6 2 2 :=
    Layout.adjacent_layout (by decide) (by decide)
  have h := distinctRows_run_precise lay (sample_input m) sample_fits (by decide)
  rw [sample_chosen] at h
  apply h.result
  intro v _ post
  have mat := post.rows
  rw [← post.order, sample_chosen] at mat
  have ids : WordsAt v 282 (Radix.encode (chosen 2 sample)) := post.selected.output.words
  rw [sample_chosen] at ids
  have tail : ∀ j, (chosen 2 sample).length ≤ j → j < 6 →
      v (282+j) = install m (282+j) := post.selected.output.untouched
  have rest := post.saved.tail
  rw [sample_chosen] at tail rest
  refine ⟨mat.count, ids, mat.words, fun j hj jn =>
    (tail j hj jn).trans (installed_high m _ (by omega)), fun j hj jn =>
    (rest j hj jn).trans (installed_high m (288+j) (by omega)), ?_⟩
  intro a lo hi
  apply (post.saved.descriptors a (by omega) (.inr ⟨lo,hi⟩)).trans
  have ne (i : ℕ) (h : i < 220 ∨ 256 ≤ i) : a ≠ i := by omega
  simp [install, Finsupp.update_apply, ne]

/-- Unequal full payloads whose first coordinates agree. -/
def projection : IntTable 5 1 := ![![1], ![2], ![1], ![-1], ![2]]
def records : IntTable 5 2 := ![![1,10], ![2,20], ![1,30], ![-1,40], ![2,50]]

theorem mapped_chosen : chosen 2 projection = [2,3,4] := by decide

theorem mapped_run {m : Mem} (input : Input (adjacent 258 5 1) 2 projection m)
    (data : Payload 288 records m) :
    Runs window mappedRows m (mappedTicks 5 1 2 2) (mappedWrites (adjacent 258 5 1) 5 5 2)
      (fun v => v 22 = 3 ∧ WordsAt v 273 [2,3,4] ∧
        WordsAt v 278 [1,30,-1,40,2,50] ∧ Edge.TableAt v 288 records) := by
  have lay : Layout window (adjacent 258 5 1) 5 1 2 :=
    Layout.adjacent_layout (by decide) (by decide)
  have pay : PayloadLayout window (adjacent 258 5 1) 288 5 2 := by
    refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩ <;>
      simp only [Finset.disjoint_left, mem_workspace, mem_rg, adjacent] <;> intros <;> omega
  have fit : Edge.FitsTable 2 projection := by
    change ∀ i j, bitCount (projection i j) ≤ 2
    decide
  have wide : Edge.FitsTable (window.env 0).width records := by
    change ∀ i j, bitCount (records i j) ≤ (window.env 0).width
    decide
  apply (mappedRows_run lay input fit (by decide) pay data wide).result
  intro v _ h
  have words : WordsAt v 273 (Radix.encode (chosen 2 projection)) := h.selected.output.words
  have mat := h.rows
  rw [mapped_chosen] at words mat
  exact ⟨mat.count, words, mat.words, h.payload.table⟩

#print axioms sample_chosen
#print axioms sample_run
#print axioms mapped_run

end Boundary
end CVPRelease.DistinctRows
