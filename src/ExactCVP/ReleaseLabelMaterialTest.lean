import ExactCVP.ReleaseLabelMaterialContiguous

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

namespace Test

def addresses := consecutive 258 2 4 2 2
def win := window 314 2 2 3
def rows : IntTable 2 2 := ![![-3,2], ![2,4]]
def shift : Fin 2 → ℤ := ![1,-2]
def pairs : Pairs 4 2 := ![(0,1),(1,1),(0,1),(1,0)]
def original : Twice.Cleared 2 2 := ⟨![![-2,3],![4,-1]], ![-1,2], 0⟩

theorem layout : Layout win addresses 2 4 2 2 :=
  consecutive_layout (by decide) (by decide)

theorem bounds : Bounds 3 original rows shift := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

/-- Write only the entry descriptors and five original input arrays.
The surrounding caller supplies arbitrary initial contents everywhere else. -/
noncomputable def payload (s : Memory) : Memory :=
  let a := (((s.update 258 (-3)).update 259 2).update 260 2).update 261 4
  let b := (a.update 262 1).update 263 (-2)
  let c := (((b.update 264 0).update 265 1).update 266 1).update 267 1
  let d := (((c.update 268 0).update 269 1).update 270 1).update 271 0
  let e := (((d.update 272 (-2)).update 273 3).update 274 4).update 275 (-1)
  (e.update 276 (-1)).update 277 2

noncomputable def entry (s : Memory) : Memory :=
  let a := (((payload s).update 210 2).update 211 2).update 212 272
  let b := (((a.update 221 4).update 222 258).update 223 262).update 224 264
  let c := (((b.update 225 278).update 226 286).update 227 294).update 228 276
  (c.update 229 298).update 230 306

theorem high (s : Memory) {i : ℕ} (hi : 256 < i) : entry s i = payload s i := by
  simp [entry, Finsupp.update_apply, show i ≠ 210 by omega, show i ≠ 211 by omega,
    show i ≠ 212 by omega, show i ≠ 221 by omega, show i ≠ 222 by omega, show i ≠ 223 by omega,
    show i ≠ 224 by omega, show i ≠ 225 by omega, show i ≠ 226 by omega, show i ≠ 227 by omega,
    show i ≠ 228 by omega, show i ≠ 229 by omega, show i ≠ 230 by omega]

theorem data (s : Memory) : Entry addresses original rows shift pairs (entry s) := by
  have args : Args addresses 4 2 2 (entry s) := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      norm_num [entry, addresses, consecutive, Finsupp.update_apply]
  refine ⟨⟨args.toGatherArgs, ?_, ?_, ?_⟩, args.num, args.base, args.target, args.mid, args.delta,
    ?_, ?_⟩
  · intro i j
    rw [high s (by change 256 < 258+_+_; omega)]
    fin_cases i <;> fin_cases j <;>
      norm_num [addresses, consecutive, payload, Finsupp.update_apply, rows]
  · intro i
    rw [high s (by change 256 < 262+_; omega)]
    fin_cases i <;> norm_num [addresses, consecutive, payload, Finsupp.update_apply, shift]
  · intro i
    rw [high s (by change 256 < 264+_; omega), high s (by change 256 < 264+_+_; omega)]
    fin_cases i <;> norm_num [addresses, consecutive, payload, Finsupp.update_apply, pairs]
  · intro i j
    rw [high s (by change 256 < 272+_+_; omega)]
    fin_cases i <;> fin_cases j <;>
      norm_num [addresses, consecutive, payload, Finsupp.update_apply, original]
  · intro i
    rw [high s (by change 256 < 276+_; omega)]
    fin_cases i <;> norm_num [addresses, consecutive, payload, Finsupp.update_apply, original]

theorem key_values : keys rows pairs = ![1,0,1,1] := by
  funext i
  have step (v : Fin 2 → ℤ) : pack v 0 = 2*(v 1 % 2) + v 0 % 2 := by
    rw [pack_unfold, dite_eq_left (by decide), pack_unfold, dite_eq_left (by decide), pack_end]
    simp
  unfold keys
  rw [step]
  fin_cases i <;> norm_num [diffs, pairs, rows]

theorem mid_values :
    mids original rows shift pairs = ![![14,-8],![10,10],![14,-8],![14,-8]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mids, Twice.Cleared.W', Twice.Cleared.image_eq, pairs, rows, shift, original,
      Fin.sum_univ_two]

theorem delta_values :
    deltas original rows pairs = ![![4,-18],![0,0],![4,-18],![-4,18]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [deltas, Twice.Cleared.Z', Twice.Cleared.image_eq, pairs, rows, original,
      Fin.sum_univ_two]

/-- Signed RAM test with a negative odd low coordinate, a negative even
high coordinate, a diagonal, a duplicate and a reversal. The final store
region ends at the exclusive limit. Cells on both sides remain unchanged. -/
theorem signed (s : Memory) :
    Runs win materialText (entry s) 1078 (writes addresses 4 2 2) (fun z =>
      IdsAt z 264 pairs ∧
      TableAt z 278 ![![0,4],![5,6],![0,4],![0,4]] ∧
      TableAt z 286 ![![-5,-2],![0,0],![-5,-2],![5,2]] ∧
      RowAt z 294 ![1,0,1,1] ∧
      TableAt z 298 ![![14,-8],![10,10],![14,-8],![14,-8]] ∧
      TableAt z 306 ![![4,-18],![0,0],![4,-18],![-4,18]] ∧
      z 257 = s 257 ∧ z 314 = s 314) := by
  obtain ⟨_, path, res⟩ := material_exact layout (data s) bounds le_rfl
  have plus : sums rows shift pairs = ![![0,4],![5,6],![0,4],![0,4]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  have minus : diffs rows pairs = ![![-5,-2],![0,0],![-5,-2],![5,2]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  have p := res.material.plus
  have q := res.material.minus
  have k := res.material.label
  have x := res.mid
  have y := res.delta
  rw [plus] at p
  rw [minus] at q
  rw [key_values] at k
  rw [mid_values] at x
  rw [delta_values] at y
  refine path.runs ⟨res.material.input.pairs, p, q, k, x, y, ?_, ?_⟩
  · rw [path.frame 257 (by
      simp [writes_eq, scratch_cells, gathered, vectors, products, both, mem_rg, addresses, consecutive]), high s (by decide)]
    norm_num [payload, Finsupp.update_apply]
  · rw [path.frame 314 (by
      simp [writes_eq, scratch_cells, gathered, vectors, products, both, mem_rg, addresses, consecutive]), high s (by decide)]
    norm_num [payload, Finsupp.update_apply]

#print axioms signed

end Test

end CVPRelease.LabelMaterial
