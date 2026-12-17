import ExactCVP.ReleaseCenterRAMWords

/-!
# Boundary runs on physical memories

Each test takes arbitrary dirty memory. Only the public descriptor and
resident inputs are written by the fixture. The available address range
ends immediately after the last input word.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

/-- With no coefficients, both loops exit immediately. In particular
there is no upper bound on the unused vector pointer. -/
theorem empty_span {m : Memory} {a : ℚ} {H row vec : ℕ} (ha : Spine.Fits H a)
    (high : 256 < row) (cnt : m 248 = 0) (base : m 249 = (row : ℤ))
    (ptr : m 250 = (vec : ℤ)) (num : m row = a.num) (den : m (row+1) = (a.den : ℤ)) :
    Runs (window row vec 0 H 0) text m (ticks 0 H 0) writes (Output a (width 0 H 0)) := by
  let f : Fin 0 → ℚ := Fin.elim0
  let x : Fin 0 → ℤ := Fin.elim0
  have h : Resident m row vec a f x :=
    ⟨cnt, base, ptr, num, den, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have b : Bounds (window row vec 0 H 0) row vec a f x H 0 :=
    tight ha (fun j => j.elim0) (fun j => j.elim0) high (by omega)
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using runs b h

/-- The empty row returns a negative offset. Address 65536 is outside
this 259-cell window and no word there is accessed. -/
theorem empty_negative (dirty : Memory) :
    let m := ((((dirty.update 248 0).update 249 257).update 250 65536).update 257 (-5)).update 258 7
    let W := window 257 65536 0 3 0
    W.hi = 259 ∧ Runs W text m 129 writes (fun u => u 222 = -5 ∧ u 223 = 7 ∧ u 250 = 65536) := by
  intro m W
  let a : ℚ := ⟨-5, 7, by decide, by decide⟩
  have fits : Spine.Fits 3 a := by constructor <;> decide
  have h : Runs W text m (ticks 0 3 0) writes (Output a (width 0 3 0)) := by
    apply empty_span fits (by decide)
    all_goals simp [m, Finsupp.update_apply, a]
  refine ⟨rfl, h.result fun u fr out => ⟨out.num, out.den, ?_⟩⟩
  rw [protected_cells fr 250 (by decide)]
  simp [m, Finsupp.update_apply]

/-- The row [1/2, 1/2, -1/3] with x = [4,-3] has repeated
denominators and opposite signs. Its raw pair (-30,12) reduces to (-5,2).
The tape header, cursor and entire high caller region survive. -/
theorem negative_noncoprime (dirty : Memory) :
    let desc := ((dirty.update 248 2).update 249 257).update 250 263
    let row := (((((desc.update 257 1).update 258 2).update 259 1).update 260 2).update 261 (-1)).update 262 3
    let m := (row.update 263 4).update 264 (-3)
    let W := window 257 263 2 2 3
    W.hi = 265 ∧ W.width = 14 ∧
      Runs W rawText m 70 scanWrites (fun u => u 20 = -30 ∧ u 21 = 12) ∧
      Runs W text m 263 writes (fun u => u 222 = -5 ∧ u 223 = 2 ∧
        u 220 = dirty 220 ∧ u 221 = dirty 221 ∧ u 224 = dirty 224 ∧ u 225 = dirty 225 ∧
        ∀ j, 240 ≤ j → j ≠ 256 → u j = m j) := by
  intro desc row m W
  let a : ℚ := ⟨1, 2, by decide, by decide⟩
  let f : Fin 2 → ℚ := ![a, ⟨-1, 3, by decide, by decide⟩]
  let x : Fin 2 → ℤ := ![4, -3]
  have data : Resident m 257 263 a f x := by
    constructor
    all_goals try (intro j; fin_cases j)
    all_goals simp [m, row, desc, Finsupp.update_apply, slot, a, f, x]
  have b : Bounds W 257 263 a f x 2 3 := by
    apply tight
    · constructor <;> decide
    · intro j; fin_cases j <;> constructor <;> decide
    · intro j; fin_cases j <;> decide
    · decide
    · intro; decide
  have hd : dotDen a f = 12 := by decide
  have hn : dotNum (dotDen a f) a f x = -30 := by decide
  have raw := raw_run b data
  have full := runs_fraction b data
  rw [hn, hd] at full
  refine ⟨rfl, rfl, raw.result fun _ _ r => ⟨r.num.trans hn, by rw [r.den, hd]; rfl⟩,
    full.result fun u fr r => ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j _ _ => protected_cells fr j (by omega)⟩⟩
  · rw [r.num]
    norm_num
  · rw [r.den]
    norm_num
  all_goals rw [protected_cells fr _ (by decide)]
  all_goals simp [m, row, desc, Finsupp.update_apply]

/-- A negative coordinate aliases the offset numerator. The raw zero
over four must be normalized to zero over one. -/
theorem zero_overlap (dirty : Memory) :
    let desc := ((dirty.update 248 1).update 249 257).update 250 257
    let m := (((desc.update 257 (-1)).update 258 2).update 259 1).update 260 2
    let W := window 257 257 1 2 1
    W.hi = 261 ∧ Runs W rawText m 45 scanWrites (fun u => u 20 = 0 ∧ u 21 = 4) ∧
      Runs W text m 178 writes (fun u => u 222 = 0 ∧ u 223 = 1 ∧ u 257 = -1) := by
  intro desc m W
  let a : ℚ := ⟨-1, 2, by decide, by decide⟩
  let f : Fin 1 → ℚ := fun _ => ⟨1, 2, by decide, by decide⟩
  let x : Fin 1 → ℤ := fun _ => -1
  have data : Resident m 257 257 a f x := by
    constructor
    all_goals try (intro j; fin_cases j)
    all_goals simp [m, desc, Finsupp.update_apply, slot, a, f, x]
  have b : Bounds W 257 257 a f x 2 1 := by
    apply tight
    · constructor <;> decide
    · intro j; constructor <;> decide
    · intro j; decide
    · decide
    · intro; decide
  have hd : dotDen a f = 4 := by decide
  have hn : dotNum (dotDen a f) a f x = 0 := by decide
  have full := runs_fraction b data
  rw [hn, hd] at full
  refine ⟨rfl, (raw_run b data).result fun _ _ r => ⟨r.num.trans hn, by rw [r.den, hd]; rfl⟩,
    full.result fun u fr r => ⟨?_, ?_, (protected_cells fr 257 (by decide)).trans data.num⟩⟩
  · rw [r.num]
    norm_num
  · rw [r.den]
    norm_num

#print axioms empty_span
#print axioms empty_negative
#print axioms negative_noncoprime
#print axioms zero_overlap

end CVPRelease.CenterRAM

