import ExactCVP.ReleaseOtherRowsMultiply

/-! # Concrete signed executions from arbitrary caller memory -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

namespace Test

/-- Construct a test entry memory. Only the caller arguments are set. -/
noncomputable def install (s : Memory) (b : Bases) (v m n : ℕ) : Memory :=
  let a := ((s.update 210 m).update 211 n).update 212 b.matrix
  let c := ((a.update 215 b.work).update 217 b.rows).update 218 b.second
  ((c.update 219 b.out).update 220 v).update 223 b.shift

theorem installed (s : Memory) (b : Bases) (v m n : ℕ) :
    Args b v m n (install s b v m n) := by
  constructor <;> norm_num [install, Finsupp.update_apply]

theorem high (s : Memory) (b : Bases) (v m n : ℕ) {j : ℕ} (hj : 223 < j) :
    install s b v m n j = s j := by
  simp [install, Finsupp.update_apply, show j ≠ 210 by omega, show j ≠ 211 by omega,
    show j ≠ 212 by omega, show j ≠ 215 by omega, show j ≠ 217 by omega, show j ≠ 218 by omega,
    show j ≠ 219 by omega, show j ≠ 220 by omega, show j ≠ 223 by omega]

def addresses := consecutive 258 3 2 2
def win := window 280 3
def rows : IntTable 3 2 := ![![-3,2], ![2,-4], ![-3,2]]
def shift : Fin 2 → ℤ := ![1,-2]
def target : Fin 2 → ℤ := ![-1,2]
def original (f g : Fin 2 → ℤ) : Twice.Cleared 2 2 :=
  ⟨![![-2,3],![4,-1]], f, g⟩

noncomputable def basis : Spec.Basis 2 2 := !![-2,3;4,-1]
noncomputable def rationalTarget : Fin 2 → ℚ := ![-1,2]

/-- The examples use the same original rational input and move the
entire target between the two translates. -/
theorem placements :
    Twice.prepare basis rationalTarget rationalTarget 0 = original target 0 ∧
    Twice.prepare basis rationalTarget 0 rationalTarget = original 0 target := by
  have den : Twice.inputDen basis rationalTarget = 1 := by decide
  simp only [Twice.prepare, den, original, Twice.Cleared.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> funext i
  all_goals
    first
    | funext j
      fin_cases i <;> fin_cases j <;> decide
    | fin_cases i <;> decide

theorem layout : Layout win addresses 3 2 2 :=
  consecutive_layout (by decide) (by decide) (by decide)

theorem bounds (f g : Fin 2 → ℤ) (hg : Fits 3 g) : Bounds 3 (original f g) rows shift := by
  refine ⟨?_,?_,?_,hg⟩
  · intro i j
    change bits ((original 0 0).matrix i j) ≤ 3
    fin_cases i <;> fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

noncomputable def inputs (s : Memory) (g : Fin 2 → ℤ) : Memory :=
  let a := (((s.update 258 (-2)).update 259 3).update 260 4).update 261 (-1)
  let c := (a.update 262 1).update 263 (-2)
  let d := (((c.update 264 (-3)).update 265 2).update 266 2).update 267 (-4)
  let e := (d.update 268 (-3)).update 269 2
  (e.update 270 (g 0)).update 271 (g 1)

noncomputable def entry (s : Memory) (g : Fin 2 → ℤ) : Memory :=
  install (inputs s g) addresses 3 2 2

theorem data (s : Memory) (f g : Fin 2 → ℤ) : Entry addresses (original f g) rows shift (entry s g) := by
  refine ⟨installed ..,?_,?_,?_,?_⟩
  · intro i j
    rw [entry, high _ _ _ _ _ (by change 223 < 258+_+_; omega)]
    fin_cases i <;> fin_cases j <;>
      norm_num [inputs, addresses, consecutive, original, Finsupp.update_apply]
  · intro j
    rw [entry, high _ _ _ _ _ (by change 223 < 262+_; omega)]
    fin_cases j <;> norm_num [inputs, addresses, consecutive, shift, Finsupp.update_apply]
  · intro i j
    rw [entry, high _ _ _ _ _ (by change 223 < 264+_+_; omega)]
    fin_cases i <;> fin_cases j <;>
      norm_num [inputs, addresses, consecutive, rows, Finsupp.update_apply]
  · intro j
    rw [entry, high _ _ _ _ _ (by change 223 < 270+_; omega)]
    fin_cases j <;> norm_num [inputs, addresses, consecutive, original, Finsupp.update_apply]

theorem untouched (s : Memory) (g : Fin 2 → ℤ) (j : ℕ) (lo : 223 < j)
    (outside : j < 258 ∨ 271 < j) : entry s g j = s j := by
  rw [entry, high _ _ _ _ _ lo]
  simp only [inputs, Finsupp.update_apply]
  repeat' rw [ite_eq_right (by omega)]

theorem left_values :
    values (original target 0) rows shift = ![![16,-22],![-40,30],![16,-22]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [values, Twice.Cleared.V', Twice.Cleared.image_eq, original, rows, shift, Fin.sum_univ_two]

theorem right_values :
    values (original 0 target) rows shift = ![![18,-26],![-38,26],![18,-26]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [values, Twice.Cleared.V', Twice.Cleared.image_eq, original, rows, shift,
      target, Fin.sum_univ_two]

/-- All 240–255 words and the two sentinels are arbitrary. The last
destination word is 279 and the exclusive ceiling is 280. -/
theorem signed_right (s : Memory) :
    Runs win rowsText (entry s target) 436 (writes addresses 3 2 2) (fun z =>
      TableAt z 264 rows ∧ TableAt z 274 ![![18,-26],![-38,26],![18,-26]] ∧
      (∀ j, 240 ≤ j → j ≤ 255 → z j = s j) ∧ z 257 = s 257 ∧ z 280 = s 280) := by
  have a := bounds 0 target (by intro j; fin_cases j <;> decide)
  obtain ⟨_, path, res, _⟩ := rows_exact layout (data s 0 target) a le_rfl
  have out := res.out
  rw [right_values] at out
  have keep := preserved layout path.frame
  refine path.runs ⟨res.input.rows, out, ?_, ?_, ?_⟩
  · intro j lo hi
    exact (keep.reserved _ lo hi).trans (untouched s target j (by omega) (by omega))
  · exact (keep.high 257 (by decide) (by decide) (by decide)).trans
      (untouched s target 257 (by decide) (by decide))
  · exact (keep.high 280 (by decide) (by decide) (by decide)).trans
      (untouched s target 280 (by decide) (by decide))

theorem signed_left (s : Memory) :
    Runs win rowsText (entry s 0) 436 (writes addresses 3 2 2) (fun z =>
      TableAt z 264 rows ∧ TableAt z 274 ![![16,-22],![-40,30],![16,-22]]) := by
  have a := bounds target 0 (fun _ => Nat.zero_le _)
  obtain ⟨_, path, res, _⟩ := rows_exact layout (data s target 0) a le_rfl
  have out := res.out
  rw [left_values] at out
  exact path.runs ⟨res.input.rows, out⟩

theorem signed_traffic : Traffic (schedule addresses (original 0 target) rows shift) 48 18 :=
  traffic ..

#print axioms placements
#print axioms signed_left
#print axioms signed_right
#print axioms signed_traffic

end Test
end CVPRelease.OtherRows
