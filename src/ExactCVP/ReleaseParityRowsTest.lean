import ExactCVP.ReleaseParityRowsBoundary

/-!
# Nonzero-PC interoperability test with no padding

The matrix starts at the exclusive source end. The keys start at the
exclusive parity end. Four buckets exceed the three input occurrences.
All memory outside the input words and descriptor comes from the caller.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open Spec (Coeff)
open CVP.Recombination (Draw)
open BucketOrder (input)

namespace Test

def draw : Draw 2 2 := (!![1, 0; 0, 1], ![1, 0])
def rows : List (Coeff 2) := [![-3, -2], ![0, -7], ![-3, -2]]
def quota : List Bool := [false, true, false, true]

/-- No writes to the old output, scratch, control or sentinel words. -/
noncomputable def payload (s : Memory) : Memory :=
  let a := ((s.update 258 (-3)).update 259 (-2)).update 260 0
  let b := ((a.update 261 (-7)).update 262 (-3)).update 263 (-2)
  let c := (((b.update 264 2).update 265 1).update 266 1).update 267 2
  (c.update 268 2).update 269 1

noncomputable def entry (s : Memory) : Memory :=
  let a := (((payload s).update 100 3).update 101 2).update 103 258
  let b := (((a.update 201 2).update 202 3).update 203 2).update 204 4
  let c := (((b.update 205 5).update 206 268).update 207 264).update 208 270
  let d := ((c.update 209 276).update 210 279).update 211 400
  (d.update 212 401).update 213 402

theorem high (s : Memory) {a : ℕ} (ha : 256 < a) : entry s a = payload s a := by
  have ne (i : ℕ) (hi : i ≤ 213) : a ≠ i := by omega
  simp (disch := decide) only [entry, Finsupp.update_apply, ne, ite_false]

theorem data (s : Memory) : DrawEntry 258 264 5 276 279 400 401 402 draw rows (entry s) := by
  constructor
  · norm_num [entry, rows, Finsupp.update_apply]
  · norm_num [entry, Finsupp.update_apply]
  · norm_num [entry, Finsupp.update_apply]
  · intro i j
    rw [high s (by omega)]
    change Fin 3 at i
    fin_cases i <;> fin_cases j <;> norm_num [payload, Finsupp.update_apply] <;> rfl
  · norm_num [B.desc, entry, rows, rowsBase, offsetBase, Finsupp.update_apply]
  · change B.Tagged (entry s) 264 [true, false, false, true]
    intro i
    rw [high s (by omega)]
    change Fin 4 at i
    fin_cases i <;> norm_num [payload, Finsupp.update_apply, B.tag]
  · change B.Tagged (entry s) 268 [true, false]
    intro i
    rw [high s (by omega)]
    change Fin 2 at i
    fin_cases i <;> norm_num [payload, Finsupp.update_apply, B.tag]

theorem fit : FitsTable 3 rows.get := by
  intro i j
  change Fin 3 at i
  fin_cases i <;> fin_cases j <;> decide

theorem price (s : Memory) : charge 17 258 270 3 2 (entry s) = 1305 := by
  simp (disch := decide) [charge, loopCharge, high, payload, Finsupp.update_apply]
  decide

def program : Program := List.replicate 17 (.halt) ++ clientProgram 17

theorem placed : At program 17 (clientProgram 17) := by
  have h : At program 0 (List.replicate 17 (.halt) ++ clientProgram 17) :=
    LinftySVP.Algorithm.Structured.At.self _
  simpa using h.right

noncomputable def start (s : Memory) (clock : ℕ) : State :=
  ⟨17, entry s, false, clock, LinftySVP.Algorithm.space (entry s)⟩

theorem layout_checks :
    B.pack quota = 5 ∧ B.pack [true, false, true] = 5 ∧
    264 < (input draw rows quota).ep ∧ (2:ℕ)^2 > rows.length ∧
    rowsBase 264 2 2 = 270 ∧ ticks 3 2 = 66 ∧ clientTicks 3 2 2 = 427 := by
  rw [R.Input.ep_eq]
  decide

theorem values :
    B.flat (parities rows.get) = [true, false, false, true, true, false] ∧
    (input draw rows quota).f = ![2, 1, 2] ∧ (input draw rows quota).g = ![0, 3, 0] := by
  refine ⟨by decide, ?_, ?_⟩ <;> funext i <;> change Fin 3 at i <;> fin_cases i <;> decide

/-- Starting at PC 17, the two returns are at PCs 32 and 90. The actual
converter time is 1305 for every caller clock and arbitrary old words. -/
theorem signed (s : Memory) (clock : ℕ) :
    ∃ v z : State,
      run program 66 (start s clock) = PMF.pure v ∧ v.pc = 32 ∧ v.time = clock + 1305 ∧
      v.halted = false ∧ B.Tagged v.mem 270 [true, false, false, true, true, false] ∧
      run program 361 v = PMF.pure z ∧ run program 427 (start s clock) = PMF.pure z ∧
      z.pc = 90 ∧ z.halted = false ∧
      B.KeysAt z.mem 276 ![2, 1, 2] ∧ B.KeysAt z.mem 279 ![0, 3, 0] ∧
      HashInputs 268 264 270 276 279 400 401 402 (input draw rows quota) z.mem ∧
      HashInputs 268 264 270 276 279 400 401 402 (input draw rows [true, false, true]) z.mem ∧
      z.mem 102 = s 102 ∧ z.mem 104 = s 104 ∧ z.mem 257 = s 257 ∧ z.mem 282 = s 282 := by
  obtain ⟨v, z, path⟩ := client_placed (H := 282) (L := 90) (t := start s clock)
    (data s) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fit rfl placed (by change 17+73 ≤ 90; decide)
  have pay := time_eq (W := window 282 3 2 3) (t := start s clock)
    (draw_layout (k := 2) (by decide) (by decide) (by decide)) (data s).entry
    fit (window_wide ..) rfl (P := program) (v := v)
      (show At program 17 (parityProgram 17) from (client_split 17 ▸ placed :
        At program 17 (parityProgram 17 ++ hashProgram 32)).left) path.convert.result
  have tags := path.prepared.result.tagged
  rw [values.1] at tags
  obtain ⟨loaded, left, right⟩ := path.keyed.pilot layout_checks.1
  rw [values.2.1] at left
  rw [values.2.2] at right
  have frame : SameOutside (clientWrites 270 276 279 3 2) (entry s) z.mem :=
    path.both.frame _ le_rfl z (by rw [path.both.result]; simp)
  refine ⟨v, z, path.convert.result, path.convert.pc, ?_, path.convert.live, tags,
    path.hash.result, path.both.result, path.both.pc, path.both.live, left, right, loaded,
    (path.keyed.pilot layout_checks.2.1).1, ?_, ?_, ?_, ?_⟩
  · change v.time = clock + charge 17 258 270 3 2 (entry s) at pay
    rwa [price] at pay
  all_goals
    rw [frame _ (by rw [mem_clientWrites]; decide)]
    norm_num [entry, payload, Finsupp.update_apply]

#print axioms program
#print axioms layout_checks
#print axioms values
#print axioms price
#print axioms signed

end Test
end CVPRelease.ParityRows
