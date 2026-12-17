import ExactCVP.ReleaseTabAllocateBoundary

/-! A noncanonical 3/24 variance, two tied boundary scores, an earlier
duplicate, arbitrary dirty gaps, a nonzero clock and a relocatable PC. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

namespace Test
open TabSelect.Test (c X y A t qSq xs zs as_rows representation)

def D : Bases := ⟨280, 293, 298, 330⟩

/-- Overlay just the durable ports and the matrix and target words. -/
noncomputable def side (s : Memory) :=
  let a := (((s.update 140 2).update 141 1).update 142 293).update 143 298
  let b := (((a.update 144 2).update 145 6).update 146 3).update 147 24
  (((b.update 293 3).update 294 0).update 298 0).update 299 9

theorem side_same (s : Memory) {i : ℕ} (lo : i < 140 ∨ 147 < i) (hi : i < 293 ∨ 299 < i) :
    side s i = s i := by
  have ne (q : ℕ) (range : (140 ≤ q ∧ q ≤ 147) ∨ (293 ≤ q ∧ q ≤ 299)) : i ≠ q := by omega
  simp [side, Finsupp.update_apply, ne]

theorem retained (s : Memory) {F : ℕ} (le : 300 ≤ F) :
    Retained ⟨280, 293, 298, F⟩ c X y (side s) := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, le_trans (by norm_num) le, le⟩
  · constructor <;> norm_num [side, c, Finsupp.update_apply]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X, side, Finsupp.update_apply]
  · intro i
    fin_cases i <;> norm_num [y, side, Finsupp.update_apply]

/-- Every other word, including compiler control and the entire new
allocation, still comes from the supplied memory. -/
noncomputable def raw (s : Memory) :=
  let a := (((s.update 280 (-2)).update 281 (-1)).update 282 2).update 283 (-2)
  let b := (((a.update 284 3).update 285 0).update 286 1).update 287 (-3)
  ((b.update 113 330).update 117 8).update 118 280

noncomputable def install (s : Memory) := side (raw s)

theorem dirty (s : Memory) {i : ℕ} (hi : 300 ≤ i) : install s i = s i := by
  rw [install, side_same _ (by omega) (by omega)]
  have ne (q : ℕ) (low : q < 300) : i ≠ q := by omega
  simp [raw, Finsupp.update_apply, ne]

theorem input (s : Memory) : Input D c X y xs (install s) := by
  have h : Retained D c X y (install s) := retained _ (by decide)
  refine ⟨⟨h.durable, ?_, ?_, ?_⟩, h.matrix, h.target, ?_⟩
  · rw [install, side_same _ (by decide) (by decide)]
    norm_num [raw, Finsupp.update_apply, D]
  · rw [install, side_same _ (by decide) (by decide)]
    norm_num [raw, Finsupp.update_apply, xs]
  · rw [install, side_same _ (by decide) (by decide)]
    norm_num [raw, Finsupp.update_apply, D]
  · intro i j
    change Fin 8 at i
    change install s (280+i.val*1+j.val) = _
    rw [install, side_same _ (by omega) (by omega)]
    fin_cases i <;> fin_cases j <;>
      norm_num [raw, Finsupp.update_apply, xs, TabSelect.Test.row]
    all_goals rfl

theorem layout : Below D 2 1 xs.length := by constructor <;> decide

theorem occurrence {v : Memory} (h : Result D c X y A t qSq xs v) :
    v 340 = 2 ∧ v 348 = 3 ∧ origin 330 8 v 2 = 3 := by
  have src := h.origins
  rw [as_rows] at src
  obtain ⟨a, i, slot, id, row, _, _, _⟩ := src ⟨2, by decide⟩
  let k : Fin (distinct xs).length := ⟨2, by decide +kernel⟩
  have atK : (distinct xs).get k = zs.get ⟨2, by decide⟩ := by
    funext x
    fin_cases x
    decide +kernel
  have same : a = k := List.nodup_iff_injective_get.mp (TableRows.distinct_nodup xs)
    (row.trans atK.symm)
  subst a
  have pos := h.last.words 2 (by decide +kernel)
  have two : v 340 = 2 := slot
  have three : v 348 = 3 := pos.trans (by decide +kernel)
  exact ⟨two, three, by change v (346+(v 340).toNat) = 3; rw [two]; exact three⟩

theorem relocated (s : Memory) (front back : Program) (clock peak : ℕ) :
    let P := front ++ (program front.length ++ back)
    let a : State := ⟨front.length, install s, false, clock, peak⟩
    ∃ z j, Execution P D c X y A t qSq xs a z j ∧ run P j a = PMF.pure z ∧
      z.pc = front.length+461 ∧ z.halted = false ∧ j ≤ 3830 ∧
      DenomRAM.Billed P a z j ∧ z.time ≤ clock + timeBound 330 front.length 2 1 8 5 ∧
      z.mem 117 = 8 ∧ z.mem 215 = 7 ∧ z.mem 41 = 5 ∧ z.mem 218 = 362 ∧ z.mem 113 = 370 ∧
      z.mem 220 = 81 ∧ TrimRAM.readRows 1 z.mem = zs ∧ WordsAt z.mem 362 [-1,2,-2,0,1] ∧
      z.mem 340 = 2 ∧ z.mem 348 = 3 ∧
      ∀ i ≤ j, ∀ v ∈ (run P i a).support,
        v.mem 329 = s 329 ∧ v.mem 361 = s 361 ∧ v.mem 367 = s 367 ∧ v.mem 370 = s 370 := by
  intro P a
  have code : At P a.pc (program a.pc) := program_at front back
  obtain ⟨z, j, e⟩ := placed (a := a) layout (input s) representation rfl code
  obtain ⟨width, mag, k, cap, _, _⟩ := TabSelect.Test.sample_cost
  have bound := e.path.bound
  rw [ticks, mag, k] at bound
  have time := e.time
  rw [width] at time
  have rows := e.value.cells
  rw [as_rows] at rows
  have words := Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp rows)
  have ids := occurrence e.value
  have pri := e.saved
  rw [k, as_rows] at pri
  refine ⟨z, j, e, e.path.path, e.returned.1, e.path.live, bound.trans (Nat.add_le_add_left cap.le _),
    e.bill, time, e.value.original.ports.count, by rw [e.value.result.active, k]; rfl,
    by rw [e.value.count, as_rows]; rfl, e.value.out, e.value.free,
    e.value.result.physical.index.ready.low.trans TabSelect.Test.min_key,
    e.value.read.trans as_rows, words, ids.1, ids.2.1, ?_⟩
  intro i le v mem
  have keep := pri i le v mem
  exact ⟨(keep.before 329 (by decide) (by decide)).trans (dirty _ (by decide)),
    (keep.denseTail 7 (by decide) (by decide)).trans (dirty _ (by decide)),
    (keep.outputTail 5 (by decide) (by decide)).trans (dirty _ (by decide)),
    (keep.after 370 (by decide)).trans (dirty _ (by decide))⟩

#print axioms dirty
#print axioms input
#print axioms occurrence
#print axioms relocated

end Test
end CVPRelease.TabAllocate
