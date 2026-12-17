import ExactCVP.ReleaseDedupPayloadBoundary

/-! # Signed, repeated and colliding payloads on dirty memory -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)

namespace Test

def sample : IntTable 5 1 := ![![-4], ![2], ![-4], ![-1], ![2]]
def ids : Pairs 5 6 := ![(0,1), (5,2), (4,1), (3,3), (5,2)]
def bases := DistinctRows.adjacent 258 5 1
def win := window 303 5 1 3

theorem layout : Layout win bases 283 293 5 1 :=
  adjacent_layout (base := 258) (by decide) (by decide)

theorem sample_width : dataWidth sample = 3 := by decide
theorem selected : chosen 3 sample = [2,3,4] := by decide

/-- Only the nine required arguments and the fifteen input words are
installed. Even cell 213 comes from the caller's arbitrary background. -/
noncomputable def install (s : Mem) : Mem :=
  let a := ((((s.update 258 (-4)).update 259 2).update 260 (-4)).update 261 (-1)).update 262 2
  let b := (((a.update 283 0).update 284 1).update 285 5).update 286 2
  let c := (((b.update 287 4).update 288 1).update 289 3).update 290 3
  let d := (c.update 291 5).update 292 2
  let e := (((d.update 210 258).update 211 5).update 212 1).update 214 263
  let f := ((e.update 215 268).update 216 273).update 217 278
  (f.update 220 283).update 221 293

theorem installed (s : Mem) : AutoInput bases 283 293 sample (idTable ids) (install s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ids_table.mp ?_⟩
  all_goals try solve | simp [bases, DistinctRows.adjacent, install, Finsupp.update_apply]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sample, bases, DistinctRows.adjacent, install, Finsupp.update_apply]
  · intro i
    fin_cases i <;> simp [ids, install, Finsupp.update_apply]

theorem uninitialized (s : Mem) (a : ℕ)
    (free : a = 213 ∨ 263 ≤ a ∧ a < 283 ∨ 293 ≤ a) : install s a = s a := by
  have miss (i : ℕ) (hi : i < 213 ∨ 213 < i ∧ i < 263 ∨ 283 ≤ i ∧ i < 293) : a ≠ i := by omega
  simp [install, Finsupp.update_apply, miss]

/-- The repeated -4 carries different ID pairs. The two occurrences of
2 carry exactly the same IDs. Positions and all three tails are checked. -/
theorem signed (s : Mem) :
    Runs win autoDedup (install s) 2217 (autoWrites bases 293 5 1 3)
      (fun z => z 213 = 3 ∧ z 217 = 278 ∧ z 22 = 3 ∧
        WordsAt z 273 [2,3,4] ∧ WordsAt z 278 [-4,-1,2] ∧
        WordsAt z 293 [4,1,3,3,5,2] ∧ IdsAt z 283 ids ∧
        (∀ j, 3 ≤ j → j < 5 → z (273+j) = s (273+j)) ∧
        (∀ j, 3 ≤ j → j < 5 → z (278+j) = s (278+j)) ∧
        ∀ j, 6 ≤ j → j < 10 → z (293+j) = s (293+j)) := by
  have path := auto_run_precise layout (installed s) (by rw [sample_width]; exact le_rfl)
    (ids_address ids (by decide))
  dsimp only at path
  rw [sample_width, selected] at path
  apply path.result
  intro z fr res
  have p := res.positions
  have rows := res.rows
  have pairs := res.pairs
  have tail : ∀ j, (chosen 3 sample).length ≤ j → j < 5 →
      z (273+j) = install s (273+j) := res.selected.untouched
  rw [selected] at p rows pairs tail
  have saved := preserved layout (k := 3) (by decide) fr
  refine ⟨res.input.args.rows.pack.exponent, res.input.args.rows.dest, rows.count,
    p, rows.words, pairs.words, ids_table.mpr res.input.pairs, ?_, ?_, ?_⟩
  · exact fun j hj hi => (tail j hj hi).trans (uninitialized s (273+j) (by omega))
  · exact fun j hj hi => (saved.rowTail j hj hi).trans (uninitialized s (278+j) (by omega))
  · exact fun j hj hi => (saved.pairTail j hj hi).trans (uninitialized s (293+j) (by omega))

end Test

#print axioms Test.layout
#print axioms Test.installed
#print axioms Test.sample_width
#print axioms Test.selected
#print axioms Test.uninitialized
#print axioms Test.signed

end CVPRelease.DedupPayload
