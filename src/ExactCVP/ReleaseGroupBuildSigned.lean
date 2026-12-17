import ExactCVP.ReleaseGroupBuildBoundary

/-! # A rectangular signed example with distinct input lengths -/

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

namespace Test

def bases : Sources := ⟨258,260,262,264,267,269,270,280⟩

def original : Twice.Cleared 2 1 := ⟨![![-2],![3]], ![-1,2], ![4,-3]⟩
def firstRows : IntTable 3 1 := ![![-3],![2],![1]]
def secondRows : IntTable 2 1 := ![![-2],![3]]
def shift : Fin 1 → ℤ := ![-2]
def pairs : Pairs 5 3 := ![(0,2),(0,1),(1,0),(0,1),(0,0)]

/-- All high input words are contiguous. Everything from 280 onward,
including the whole sort area, already belongs to the arbitrary background. -/
noncomputable def payload (s : Memory) : Memory :=
  let a := (((s.update 258 (-2)).update 259 3).update 260 (-1)).update 261 2
  let b := (((a.update 262 4).update 263 (-3)).update 264 (-3)).update 265 2
  let c := (((b.update 266 1).update 267 (-2)).update 268 3).update 269 (-2)
  let d := (((c.update 270 0).update 271 2).update 272 0).update 273 1
  let e := (((d.update 274 1).update 275 0).update 276 0).update 277 1
  (e.update 278 0).update 279 0

noncomputable def entry (s : Memory) := install (payload s) bases 3 5 2 2 1

theorem outside (s : Memory) (i : ℕ) (hi : 256 < i) (miss : i < 258 ∨ 280 ≤ i) :
    entry s i = s i := by
  rw [entry, high _ _ _ _ _ _ _ hi]
  have ne (j : ℕ) (lo : 258 ≤ j) (up : j < 280) : i ≠ j := by omega
  simp [payload, Finsupp.update_apply, ne]

theorem layout : Space bases 3 5 2 2 1 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> decide

theorem bounds : Bounds 3 original firstRows secondRows shift := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro j
    fin_cases j
    decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

theorem data (s : Memory) : Entry bases original firstRows secondRows shift pairs (entry s) := by
  have atData (i : ℕ) (hi : 256 < i) : entry s i = payload s i := high _ _ _ _ _ _ _ hi
  refine ⟨installed .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bases, atData, payload, Finsupp.update_apply, original]
  · intro j
    fin_cases j <;> norm_num [bases, atData, payload, Finsupp.update_apply, original]
  · intro j
    fin_cases j <;> norm_num [bases, atData, payload, Finsupp.update_apply, original]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bases, atData, payload, Finsupp.update_apply, firstRows]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bases, atData, payload, Finsupp.update_apply, secondRows]
  · intro j
    fin_cases j
    norm_num [bases, atData, payload, Finsupp.update_apply, shift]
  · intro i
    fin_cases i <;> norm_num [bases, atData, payload, Finsupp.update_apply, pairs]

theorem keys : LabelMaterial.keys firstRows pairs = ![0,1,1,1,0] := by
  funext i
  have step (d : Fin 1 → ℤ) : LabelMaterial.pack d 0 = d 0 % 2 := by
    rw [LabelMaterial.pack_unfold, dite_eq_left (by decide), LabelMaterial.pack_end]
    simp
  unfold LabelMaterial.keys
  rw [step]
  fin_cases i <;> decide

theorem mids : LabelMaterial.mids original firstRows shift pairs =
    ![![10,-16], ![8,-13], ![8,-13], ![8,-13], ![18,-28]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

theorem deltas : LabelMaterial.deltas original firstRows pairs =
    ![![8,-12], ![10,-15], ![-10,15], ![10,-15], ![0,0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

theorem others : OtherRows.values original secondRows shift = ![![4,-12], ![-16,18]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

theorem sorted : Radix.passes (packed firstRows pairs) (List.finRange 5) 1 = [0,4,1,2,3] := by
  decide

theorem chronological : GroupOrder.descriptors (packed firstRows pairs) = [(2,3),(0,2)] := by
  decide

theorem chosen_order : chosen (records firstRows pairs) = [![1],![0]] := by
  rw [← chosen_eq]
  have last : StableLast.lastIDs (packed firstRows pairs) = [3,4] := by decide
  rw [last]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor <;> funext j <;> fin_cases j <;> decide

theorem count : groups firstRows pairs = 2 := by rw [groups, chosen_order]; rfl

/-- Key 1 is emitted first, despite key 0 occurring first and sorting
first. The repeated pair and the reversed pair have distinct raw IDs. -/
def Check (s z : Memory) : Prop :=
  z 22 = 2 ∧ z 201 = 320 ∧ z 204 = 335 ∧ z 219 = 316 ∧ z 249 = 345 ∧
  WordsAt z 320 [0,4,1,2,3] ∧ WordsAt z 335 [2,3,0,2] ∧
  LabelMaterial.IdsAt z 270 pairs ∧ RowAt z 290 ![0,1,1,1,0] ∧
  TableAt z 295 ![![10,-16], ![8,-13], ![8,-13], ![8,-13], ![18,-28]] ∧
  TableAt z 305 ![![8,-12], ![10,-15], ![-10,15], ![10,-15], ![0,0]] ∧
  TableAt z 316 ![![4,-12], ![-16,18]] ∧ z 257 = s 257 ∧
  (∀ i, 339 ≤ i → z i = s i)

theorem read_back {s z : Memory}
    (d : Result bases original firstRows secondRows shift pairs (entry s) z) : Check s z := by
  obtain ⟨num, ids, desc⟩ := d.words
  rw [count] at num
  rw [sorted] at ids
  rw [chronological] at desc
  have key := d.material.material.label
  have mid := d.material.mid
  have delta := d.material.delta
  have other := d.other.out
  rw [keys] at key
  rw [mids] at mid
  rw [deltas] at delta
  rw [others] at other
  refine ⟨num, d.order.slots.sorted.saved.args.dest, d.order.dest, d.other.input.args.out,
    d.next, ids, desc, d.input.ids, key, mid, delta, other,
    (d.saved.parked 257 (by decide) (by decide)).trans (outside s _ (by decide) (by decide)), ?_⟩
  intro i hi
  have tail := d.saved.suffix
  rw [count] at tail
  exact (tail i hi).trans (outside s i (by omega) (by omega))

theorem signed (s : Memory) :
    Runs (window bases 3 5 2 2 1 3) buildText (entry s) 1988 (writes bases 5 2 2 1 2) (Check s) := by
  have path := run_local layout (data s) bounds
  rw [count] at path
  exact path.result fun _ _ d => read_back d

#print axioms layout
#print axioms data
#print axioms chosen_order
#print axioms chronological
#print axioms read_back
#print axioms signed

end Test
end CVPRelease.GroupBuild
