import ExactCVP.ReleaseSparsePairsBoundary

/-!
# A rectangular rational test with repeated and distinct minimizers

The denominator is 16. The two input lengths are different and the shift
is negative. IDs 1, 2 and 5 attain 80. ID 2 has a different coefficient,
while ID 5 repeats ID 1. The answer occupies the last word of the window.
All initial scratch and output cells are inherited from arbitrary memory.
-/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

namespace Test

def A : Basis 2 1 := Matrix.of ![![⟨1, 2, by decide, by decide⟩], ![⟨-1, 1, by decide, by decide⟩]]
def target : Fin 2 → ℚ := ![⟨1, 4, by decide, by decide⟩, ⟨-1, 2, by decide, by decide⟩]
def xs : List (Coeff 1) := [![-2], ![-1]]
def ys : List (Coeff 1) := [![1], ![4], ![3]]
def shift : Coeff 1 := ![-1]
def D := packed 258 2 1 2 3

theorem scale : CVPBase.Distance.denominator A target = 16 := by
  rw [CVPBase.Distance.denominator, Fin.prod_univ_two]
  simp only [Fin.prod_univ_one]
  decide

theorem cleared :
    ScoreRAM.clearedX A target = ![![8], ![-16]] ∧ ScoreRAM.clearedV A target = ![4,-8] := by
  constructor
  · funext i j
    rw [ScoreRAM.clearedX, scale]
    fin_cases i <;> fin_cases j <;> decide
  · funext i
    rw [ScoreRAM.clearedV, scale]
    fin_cases i <;> decide

theorem ordered : rows xs.get ys.get shift = ![![-2],![1],![0],![-1],![2],![1]] := by
  funext i j
  change Fin 6 at i
  fin_cases i <;> fin_cases j <;> decide

theorem distances : ScoreRAM.scores (ScoreRAM.clearedX A target) (ScoreRAM.clearedV A target)
    (rows xs.get ys.get shift) = ![2000,80,80,720,720,80] := by
  rw [cleared.1, cleared.2, ordered]
  funext i
  change Fin 6 at i
  fin_cases i <;> norm_num [ScoreRAM.scores, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot,
    Fin.sum_univ_two, Fin.sum_univ_one]

theorem fit : (∀ x ∈ xs, Fits 3 x) ∧ (∀ y ∈ ys, Fits 3 y) ∧ Fits 3 shift := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx j
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> fin_cases j <;> decide
  · intro y hy j
    simp only [ys, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> fin_cases j <;> decide
  · intro j
    fin_cases j
    decide

theorem layout : Layout (window 281 A target 3 2 3) D 2 1 2 3 :=
  packed_layout (by decide) (by change finish 258 2 1 2 3 ≤ 281; decide)

/-- Populate only the ABI registers, leaving scratch and every high word unchanged. -/
noncomputable def descriptor (s : LinftySVP.Algorithm.Memory) (d : Bases) (m n u v : ℕ) :=
  let a := (((s.update 200 u).update 201 v).update 203 d.x).update 204 d.y
  let b := (((a.update 205 d.shift).update 206 d.answer).update 210 m).update 211 n
  (((b.update 212 d.matrix).update 213 d.target).update 214 d.sums).update 216 d.scores

theorem descriptor_args (s : LinftySVP.Algorithm.Memory) (d : Bases) (m n u v : ℕ) :
    Args d m n u v (descriptor s d m n u v) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> simp [descriptor, Finsupp.update_apply]

theorem descriptor_high (s : LinftySVP.Algorithm.Memory) (d : Bases) (m n u v j : ℕ)
    (high : 256 < j) : descriptor s d m n u v j = s j := by
  simp [descriptor, Finsupp.update_apply, show j ≠ 200 by omega, show j ≠ 201 by omega,
    show j ≠ 203 by omega, show j ≠ 204 by omega, show j ≠ 205 by omega, show j ≠ 206 by omega,
    show j ≠ 210 by omega, show j ≠ 211 by omega, show j ≠ 212 by omega, show j ≠ 213 by omega,
    show j ≠ 214 by omega, show j ≠ 216 by omega]

noncomputable def data (s : LinftySVP.Algorithm.Memory) :=
  let a := ((s.update 258 (-2)).update 259 (-1)).update 260 1
  let b := ((a.update 261 4).update 262 3).update 263 (-1)
  (((b.update 264 8).update 265 (-16)).update 266 4).update 267 (-8)

noncomputable def entry (s : LinftySVP.Algorithm.Memory) := descriptor (data s) D 2 1 2 3

theorem input (s : LinftySVP.Algorithm.Memory) : Resident D A target xs ys shift (entry s) := by
  unfold Resident
  rw [cleared.1, cleared.2]
  refine ⟨descriptor_args .., ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    change Fin 2 at i
    fin_cases i <;> fin_cases j <;> rw [entry, descriptor_high _ _ _ _ _ _ _ (by decide)] <;>
      simp [data, D, packed, Finsupp.update_apply, xs]
  · intro i j
    change Fin 3 at i
    fin_cases i <;> fin_cases j <;> rw [entry, descriptor_high _ _ _ _ _ _ _ (by decide)] <;>
      simp [data, D, packed, Finsupp.update_apply, ys]
  · intro j
    fin_cases j
    rw [entry, descriptor_high _ _ _ _ _ _ _ (by decide)]
    simp [data, D, packed, Finsupp.update_apply, shift]
  · intro i j
    fin_cases i <;> fin_cases j <;> rw [entry, descriptor_high _ _ _ _ _ _ _ (by decide)] <;>
      simp [data, D, packed, Finsupp.update_apply]
  · intro i
    fin_cases i <;> rw [entry, descriptor_high _ _ _ _ _ _ _ (by decide)] <;>
      simp [data, D, packed, Finsupp.update_apply]

theorem first {i : Fin 6} (win : ScoreRAM.Best ![2000,80,80,720,720,80] 6 i) : i = 1 := by
  have least := win.minimal 1 (by decide)
  have earlier := win.first 1 (by decide)
  fin_cases i
  · norm_num at least
  · rfl
  · norm_num at earlier
  · norm_num at least
  · norm_num at least
  · norm_num at earlier

theorem signed_tie (s : LinftySVP.Algorithm.Memory) :
    Runs (window 281 A target 3 2 3) searchText (entry s) 648 (searchWrites D 6 1) (fun b =>
      Result D A target xs ys shift b ∧ b 215 = 6 ∧
      b 268 = -2 ∧ b 269 = 1 ∧ b 270 = 0 ∧ b 271 = -1 ∧ b 272 = 2 ∧ b 273 = 1 ∧
      b 274 = 2000 ∧ b 275 = 80 ∧ b 276 = 80 ∧ b 277 = 720 ∧ b 278 = 720 ∧ b 279 = 80 ∧
      b 33 = 1 ∧ b 220 = 80 ∧ b 50 = 269 ∧ b 280 = 1 ∧
      b 28 = 274 ∧ b 31 = 280 ∧ b 53 = 281 ∧ b 257 = s 257 ∧ b 281 = s 281) := by
  obtain ⟨b, path, r⟩ := list_exact (xs := xs) (ys := ys) layout (input s) fit.1 fit.2.1 fit.2.2
  have z := r.integer.scan.sums
  have f := r.integer.scan.scores
  obtain ⟨i, win, idx, minimum, ptr, copy⟩ := r.integer.scan.winner (by decide)
  rw [distances] at win minimum f
  rw [ordered] at z copy
  rw [first win] at idx minimum ptr copy
  let : NeZero (xs.length*ys.length) := ⟨by decide⟩
  apply path.runs
  refine ⟨r, r.integer.count, z 0 0, z 1 0, z 2 0, z 3 0, z 4 0, z 5 0,
    f 0, f 1, f 2, f 3, f 4, f 5, idx, minimum, ptr, copy 0, r.integer.scan.sumEnd,
    r.integer.scan.scoreEnd, r.integer.scan.cursor.dest, ?_, ?_⟩
  · rw [high_frame path.frame (j := 257) (by decide) (by simp [outputs, mem_rg, D, packed, xs, ys]),
      entry, descriptor_high _ _ _ _ _ _ _ (by decide)]
    simp [data, Finsupp.update_apply]
  · rw [high_frame path.frame (j := 281) (by decide) (by simp [outputs, mem_rg, D, packed, xs, ys]),
      entry, descriptor_high _ _ _ _ _ _ _ (by decide)]
    simp [data, Finsupp.update_apply]

#print axioms signed_tie

end Test
end CVPRelease.SparsePairs
