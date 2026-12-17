import ExactCVP.ReleaseTabSelectBoundary

/-! A dirty-memory fixture for a rectangular, noncanonically scaled
problem. Only entry arguments and input words are installed. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

namespace Test

def A : Basis 2 1 := fun i _ =>
  if i.val = 0 then ⟨1, 2, by decide, by decide⟩ else 0
def t : Fin 2 → ℚ := fun i =>
  if i.val = 0 then 0 else ⟨3, 2, by decide, by decide⟩
def qSq : ℚ := ⟨1, 8, by decide, by decide⟩
def X : IntTable 2 1 := fun i _ => if i.val = 0 then 3 else 0
def y : Fin 2 → ℤ := fun i => if i.val = 0 then 0 else 9
def c : Scalars := ⟨2, 6, 3, 24⟩
def B := adjacent 258 2 1 8
def row (a : ℤ) : Coeff 1 := fun _ => a
def xs := [-2, -1, 2, -2, 3, 0, 1, -3].map row
def zs := [-1, 2, -2, 0, 1].map row

theorem representation : Represents c X y A t qSq := by
  have half : (⟨1, 2, by decide, by decide⟩ : ℚ) = 1/2 := by decide +kernel
  have three : (⟨3, 2, by decide, by decide⟩ : ℚ) = 3/2 := by decide +kernel
  have eighth : qSq = 1/8 := by decide +kernel
  refine ⟨by decide, ?_, ?_, by decide, ?_⟩
  · intro i j
    fin_cases i <;> norm_num [X, c, A, half]
  · intro i
    fin_cases i <;> norm_num [y, c, t, three]
  · norm_num [c, eighth]

theorem observed :
    (distinct xs).map (fun z => z 0) = [-1,2,-2,3,0,1,-3] ∧
    (answer c A t qSq xs).map (fun z => z 0) = [-1,2,-2,0,1] := by
  decide +kernel

theorem as_rows : answer c A t qSq xs = zs := by
  have inj : Function.Injective (fun z : Coeff 1 => z 0) := by
    intro a b h
    funext j
    fin_cases j
    exact h
  exact (List.map_injective_iff.mpr inj) observed.2

/-- Test fixture only. In particular, no initial contents are prescribed
for 22, 41, 200, 202, 203, 213, or any temporary array. -/
noncomputable def install (m : Memory) : Memory :=
  let a := (((m.update 258 (-2)).update 259 (-1)).update 260 2).update 261 (-2)
  let b := (((a.update 262 3).update 263 0).update 264 1).update 265 (-3)
  let d := (((b.update 306 3).update 307 0).update 308 0).update 309 9
  let e := (((d.update 210 258).update 211 8).update 212 1).update 214 266
  let f := ((e.update 215 274).update 216 282).update 217 290
  let g := (((f.update 230 2).update 231 306).update 232 308).update 233 266
  let h := ((g.update 234 274).update 235 298).update 236 2
  ((h.update 237 6).update 238 3).update 239 24

theorem dirty (m : Memory) (i : ℕ) (lo : 266 ≤ i) (hi : i < 306) : install m i = m i := by
  have ne (j : ℕ) (outside : j < 266 ∨ 306 ≤ j) : i ≠ j := by omega
  simp [install, Finsupp.update_apply, ne]

theorem descriptor (m : Memory) : Args B c 2 1 8 (install m) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [B, adjacent, DistinctRows.adjacent, c, install, Finsupp.update_apply]

theorem input (m : Memory) : Input B c X y xs (install m) := by
  refine ⟨descriptor m, ?_, ?_, ?_⟩
  · intro i j
    change install m (306+i.val*1+j.val) = _
    fin_cases i <;> fin_cases j <;> norm_num [X, install, Finsupp.update_apply]
  · intro i
    change install m (308+i.val) = _
    fin_cases i <;> norm_num [y, install, Finsupp.update_apply]
  · intro i j
    change Fin 8 at i
    change install m (258+i.val*1+j.val) = _
    fin_cases i <;> fin_cases j <;> norm_num [xs, row, install, Finsupp.update_apply]
    all_goals rfl

#print axioms representation
#print axioms observed
#print axioms input

end Test
end CVPRelease.TabSelect
