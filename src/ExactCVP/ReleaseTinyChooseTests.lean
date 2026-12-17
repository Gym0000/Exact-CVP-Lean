import ExactCVP.ReleaseTinyChooseBoundary

/-!
# Concrete signed calls

All examples use scale six. In the rank-one fixtures, the three
coefficient words occupy 260 through 262 and the score cache ends
exactly at the window limit. The initial memory is arbitrary outside
the handoff, including old cache entries and low scratch words.
-/

namespace CVPRelease.TinyChoose.Test

open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis)
open Split (IntTable)
open Tiny (table integerQ fraction)
open MixedRadix (best decode)

variable (s : LinftySVP.Algorithm.Memory)

def line (d : ℤ) : Basis 1 1 := fun _ _ => integerQ d
def goal (v : ℤ) : Fin 1 → ℚ := fun _ => fraction v 6
def matrix (d : ℤ) : IntTable 1 1 := fun _ _ => 6*d
def target (v : ℤ) : Fin 1 → ℤ := fun _ => v
def candidates (z : ℤ) : IntTable 3 1 := fun i _ => z + i.val

noncomputable def entry (d v z : ℤ) : LinftySVP.Algorithm.Memory :=
  let u := (((s.update 240 1).update 241 1).update 250 258).update 251 259
  let r := ((u.update 214 260).update 215 3).update 216 263
  let h := (r.update 258 (6*d)).update 259 v
  ((h.update 260 z).update 261 (z+1)).update 262 (z+2)

theorem input (d v z : ℤ) :
    Handoff 258 259 260 263 (matrix d) (target v) (candidates z) (entry s d v z) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try first
    | (intro i j; fin_cases i <;> fin_cases j)
    | (intro i; fin_cases i)
  all_goals norm_num [entry, Finsupp.update_apply, matrix, target, candidates]

theorem layout : Layout 258 259 260 263 1 1 3 :=
  Layout.of_chain (by decide) (by decide) (by decide) (by decide)

theorem scaled (d v : ℤ) : Scaled (line d) (goal v) (matrix d) (target v) 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j
    simp [matrix, line, Tiny.integerQ_eq]
  · intro i
    norm_num [target, goal, Tiny.fraction_eq, Rat.mkRat_eq_div]
    ring

/-- Three scalar coordinate checks certify the entire resident leaf list. -/
theorem ordered {d v z : ℤ}
    (h : ∀ i : Fin 3, candidates z i 0 = decode (line d) (goal v) (table (line d)) i.val 0) :
    Ordered (line d) (goal v) (candidates z) := by
  rw [Ordered, ← rows_ordered (line d) (goal v)]
  apply congrArg List.ofFn
  funext i j
  rw [Subsingleton.elim j 0]
  exact h i

/-- Convert the checked call to scalar observations at all three slots.
The expected ID and values are verified below using kernel reduction. -/
private theorem check_line (d v z : ℤ) (i : ℕ) (ans a b c : ℤ)
    (order : Ordered (line d) (goal v) (candidates z))
    (id : index (line d) (goal v) = i)
    (value : best (line d) (goal v) (table (line d)) 0 = ans)
    (scores : (6*d*z-v)^2 = a ∧ (6*d*(z+1)-v)^2 = b ∧ (6*d*(z+2)-v)^2 = c) :
    Runs (arena (entry s d v z) 258 259 260 263 1 1 3) text (entry s d v z) 164 (writes 263 3)
      (fun u => u 33 = (i : ℤ) ∧ u 202 = ((260+i : ℕ) : ℤ) ∧ u 204 = 266 ∧
        u (u 202).toNat = ans ∧ u 220 = u (263+i) ∧
        u 263 = a ∧ u 264 = b ∧ u 265 = c ∧ u 266 = s 266 ∧ u 255 = s 255) := by
  obtain ⟨u, path, r⟩ := exact_result (W := arena (entry s d v z) 258 259 260 263 1 1 3)
    (scaled d v) order layout le_rfl (input s d v z) le_rfl (ScoreRAM.window_fits ..)
  have atCell (j : Fin 3) : u (263+j.val) = (6*d*(z+j.val)-v)^2 := by
    rw [r.cache j]
    simp [ScoreRAM.scores, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot,
      matrix, target, candidates]
  obtain ⟨_, _, _, _, _, _, _, _, cache⟩ := r.address
  rw [r.id, id, Int.toNat_natCast] at cache
  apply path.runs
  refine ⟨by rw [r.id, id], by rw [r.ptr, id, Nat.mul_one], r.free, (r.selected 0).trans value,
    cache.symm, (atCell 0).trans (by simpa using scores.1), (atCell 1).trans scores.2.1, (atCell 2).trans scores.2.2,
    (r.keep.above 266 (by decide)).trans ?_, (r.keep.caller 255 (by decide) (by decide)).trans ?_⟩
  all_goals simp [entry, Finsupp.update_apply]

/-- Target +1/2 gives the tied pair 0 and 1 at IDs zero and one. -/
theorem positive_half :
    Runs (arena (entry s 1 3 0) 258 259 260 263 1 1 3) text (entry s 1 3 0) 164 (writes 263 3)
      (fun u => u 33 = 0 ∧ u 202 = 260 ∧ u 204 = 266 ∧ u (u 202).toNat = 0 ∧
        u 220 = u 263 ∧ u 263 = 9 ∧ u 264 = 9 ∧ u 265 = 81 ∧ u 266 = s 266 ∧ u 255 = s 255) :=
  check_line s 1 3 0 0 0 9 9 81 (ordered (by intro i; fin_cases i <;> decide))
    (by decide) (by decide) (by decide)

/-- Target -1/2 gives the tied pair -1 and 0. The signed word -1 wins. -/
theorem negative_half :
    Runs (arena (entry s 1 (-3) (-1)) 258 259 260 263 1 1 3) text
      (entry s 1 (-3) (-1)) 164 (writes 263 3)
      (fun u => u 33 = 0 ∧ u 202 = 260 ∧ u 204 = 266 ∧ u (u 202).toNat = -1 ∧
        u 220 = u 263 ∧ u 263 = 9 ∧ u 264 = 9 ∧ u 265 = 81 ∧ u 266 = s 266 ∧ u 255 = s 255) :=
  check_line s 1 (-3) (-1) 0 (-1) 9 9 81 (ordered (by intro i; fin_cases i <;> decide))
    (by decide) (by decide) (by decide)

/-- With a negative matrix entry the winner is the second physical row. -/
theorem negative_matrix :
    Runs (arena (entry s (-1) 2 (-1)) 258 259 260 263 1 1 3) text
      (entry s (-1) 2 (-1)) 164 (writes 263 3)
      (fun u => u 33 = 1 ∧ u 202 = 261 ∧ u 204 = 266 ∧ u (u 202).toNat = 0 ∧
        u 220 = u 264 ∧ u 263 = 16 ∧ u 264 = 4 ∧ u 265 = 64 ∧ u 266 = s 266 ∧ u 255 = s 255) :=
  check_line s (-1) 2 (-1) 1 0 16 4 64 (ordered (by intro i; fin_cases i <;> decide))
    (by decide) (by decide) (by decide)

/-- On the zero matrix and zero target, the first row is nonzero. -/
theorem singular :
    Runs (arena (entry s 0 0 (-1)) 258 259 260 263 1 1 3) text
      (entry s 0 0 (-1)) 164 (writes 263 3)
      (fun u => u 33 = 0 ∧ u 202 = 260 ∧ u 204 = 266 ∧ u (u 202).toNat = -1 ∧
        u 220 = u 263 ∧ u 263 = 0 ∧ u 264 = 0 ∧ u 265 = 0 ∧ u 266 = s 266 ∧ u 255 = s 255) :=
  check_line s 0 0 (-1) 0 (-1) 0 0 0 (ordered (by intro i; fin_cases i <;> decide))
    (by decide) (by decide) (by decide)

/-- The matrix has zero columns and the coefficient row ends at its
own base. Only one signed target word is read before the cache is built. -/
noncomputable def emptyEntry : LinftySVP.Algorithm.Memory :=
  let u := (((s.update 240 0).update 241 1).update 250 258).update 251 258
  (((u.update 214 259).update 215 1).update 216 259).update 258 (-3)

theorem empty_stride :
    Runs (arena (emptyEntry s) 258 258 259 259 1 0 1) text (emptyEntry s) 52 (writes 259 1)
      (fun b => b 33 = 0 ∧ b 202 = 259 ∧ b 204 = 260 ∧ b 259 = 9 ∧ b 220 = b 259 ∧
        Edge.RowAt b (b 202).toNat (best (0 : Basis 1 0) (goal (-3)) (table 0)) ∧
        Preserved 259 1 (emptyEntry s) b) ∧ PrefixIn text (emptyEntry s) 52 (writes 259 1) := by
  have l : Layout 258 258 259 259 1 0 1 :=
    Layout.of_chain (by decide) (by decide) (by decide) (by decide)
  have ports : Ports 258 258 259 259 1 0 1 (emptyEntry s) := by
    constructor <;> norm_num [emptyEntry, Finsupp.update_apply]
  have data : Edge.RowAt (emptyEntry s) 258 (target (-3)) := by
    intro i
    fin_cases i
    norm_num [emptyEntry, Finsupp.update_apply, target]
  have call := zero_rank (0 : Basis 1 0) (goal (-3)) (e := 6) (by decide)
    (scaled 1 (-3)).target l ports data
  rw [show ∑ i, (target (-3) i)^2 = 9 by norm_num [target]] at call
  exact call

/-- A singular rectangular example. The first column vanishes and IDs
3, 4 and 5 are tied at zero. The stride is two and the coefficient
table precedes both original arrays. -/
def plane : Basis 1 2 := fun _ j => integerQ j.val
def planeX : IntTable 1 2 := fun _ j => 6 * (j.val : ℤ)

theorem plane_layout : Layout 277 276 258 279 1 2 9 :=
  ⟨by decide, by decide, by decide, .inr (by decide), .inr (by decide), .inr (by decide),
    by decide, by decide, by decide⟩

theorem later_tie (h : Handoff 277 276 258 279 planeX 0 (rows plane 0) s) :
    Runs (arena s 277 276 258 279 1 2 9) text s 560 (writes 279 9) (fun b =>
      b 33 = 3 ∧ b 202 = 264 ∧ b 204 = 288 ∧ b 264 = -1 ∧ b 265 = 0 ∧
      b 220 = 0 ∧ b 279 = 36 ∧ b 282 = 0 ∧ b 283 = 0 ∧ b 284 = 0 ∧
      Edge.RowAt b (b 202).toNat (best plane 0 (table plane))) := by
  have scale : Scaled plane 0 planeX 0 6 :=
    ⟨by decide, by simp [plane, planeX, Tiny.integerQ_eq], by simp⟩
  obtain ⟨b, path, r⟩ := exact_result (W := arena s 277 276 258 279 1 2 9)
    scale (rows_ordered plane 0) plane_layout le_rfl h le_rfl (ScoreRAM.window_fits ..)
  have cell (i : Fin 9) :
      b (279+i.val) = (6 * rows plane 0 i 1)^2 := by
    rw [r.cache i]
    simp [ScoreRAM.scores, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot, planeX, Fin.sum_univ_two]
  have atID (i : Fin 9) (j : Fin 2) :
      b (258+i.val*2+j.val) = rows plane 0 i j := r.input.coeff i j
  obtain ⟨_, _, _, _, _, _, _, _, cache⟩ := r.address
  rw [r.id, Int.toNat_natCast] at cache
  have a0 : b 279 = 36 := (cell 0).trans (by decide)
  have a1 : b 280 = 36 := (cell 1).trans (by decide)
  have a2 : b 281 = 36 := (cell 2).trans (by decide)
  have z : b 282 = 0 := (cell 3).trans (by decide)
  have min := r.minimum (3 : Fin 9)
  have nn : 0 ≤ b 220 := r.value.symm ▸ ScoreRAM.score_nonneg _ _ _
  have val : b 220 = 0 := le_antisymm (min.1.trans_eq z) nn
  have le : index plane 0 ≤ 3 := by
    have first := min.2.1 (val.trans z.symm)
    rw [r.id, Int.toNat_natCast] at first
    exact first
  have ix : index plane 0 = 3 := by
    rcases show index plane 0 = 0 ∨ index plane 0 = 1 ∨ index plane 0 = 2 ∨
        index plane 0 = 3 by omega with e | e | e | e
    · rw [e] at cache
      exact absurd (a0.symm.trans (cache.trans val)) (by decide)
    · rw [e] at cache
      exact absurd (a1.symm.trans (cache.trans val)) (by decide)
    · rw [e] at cache
      exact absurd (a2.symm.trans (cache.trans val)) (by decide)
    · exact e
  have ptr : b 202 = 264 := by rw [r.ptr, ix]; rfl
  apply path.runs
  exact ⟨by rw [r.id, ix]; rfl, ptr, r.free, (atID 3 0).trans (by decide),
    (atID 3 1).trans (by decide), val, a0, z,
    (cell 4).trans (by decide), (cell 5).trans (by decide), r.selected⟩

#print axioms input
#print axioms layout
#print axioms scaled
#print axioms ordered
#print axioms check_line
#print axioms positive_half
#print axioms negative_half
#print axioms negative_matrix
#print axioms singular
#print axioms empty_stride
#print axioms plane_layout
#print axioms later_tie

end CVPRelease.TinyChoose.Test
