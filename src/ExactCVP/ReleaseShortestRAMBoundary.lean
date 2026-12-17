import ExactCVP.ReleaseShortestRAMProvenance

/-! A rectangular example with a nonminimal clearing scale of six. A doubled
difference beats both units. Two different late ties, a rejection, a decoded
zero, and a losing 129-bit coefficient are all retained at their original IDs. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

namespace Boundary

open Spec (Coeff)
open SVPBoost (Tape)
open SVPBoost.Boundary (matrix independent)
open RationalChart

def X : IntTable 3 2 := ![![24,24], ![0,3], ![0,0]]

theorem cleared : Cleared matrix X 6 := by
  refine ⟨by norm_num, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrix, X, Exact.integer_eq, Exact.div_eq, Exact.zero_eq]

def pair : Coeff 2 := ![-2,2]
def huge : Coeff 2 := ![-(2^128),0]
def replies : Tape 2 := [none, some 0, some pair, some ![2,-2], some huge, some pair]

def Z : IntTable 8 2 := ![![1,0], ![0,1], ![0,0], ![0,0], pair, ![2,-2], huge, pair]

theorem all_rows : rows replies = Z := by
  funext i j
  change Fin 8 at i
  fin_cases i <;> fin_cases j <;> rfl

def keys : Fin 8 → ℤ := ![576,585,0,0,36,36,576*2^256,36]

theorem scores_eq : scores X 0 (rows replies) = keys := by
  rw [all_rows]
  funext i
  change Fin 8 at i
  fin_cases i <;>
    norm_num [scores, score, square, dot, Fin.sum_univ_two, Fin.sum_univ_three, X, Z, keys, pair, huge]

theorem index : chosen X (by decide) replies = (4 : Fin 8) := by
  unfold chosen
  rw [scores_eq]
  change leader keys (by decide) 8 = 4
  decide

theorem selected : SVPBoost.select matrix (by decide) Greedy.tie replies = pair := by
  rw [← chosen_eq cleared independent, index, all_rows]
  rfl

theorem missing : SVPBoost.select matrix (by decide) Greedy.tie [none,none,none] =
    SVPBoost.unit ⟨0,by decide⟩ := by
  rw [SVPBoost.no_candidates _ _ _ _ (by simp)]
  funext j
  fin_cases j <;> decide

theorem layout (w : ℕ) : Buffers (window 291 w 3 2) 258 264 267 283 3 2 replies.length :=
  ⟨⟨by decide, by decide, by decide, by decide, by change _ ≤ 291; decide,
    by change _ ≤ 291; decide, by change _ ≤ 291; decide, by change _ ≤ 291; decide,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide)),
    apart_disjoint (.inl (by decide))⟩,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide))⟩

/-- Initialize only required cells in an otherwise arbitrary memory image. -/
noncomputable def entry (s : LinftySVP.Algorithm.Memory) : LinftySVP.Algorithm.Memory :=
  let h := (((s.update 210 3).update 211 2).update 212 258).update 213 264
  let ports := ((h.update 214 267).update 216 283).update 126 6
  let b := (((ports.update 258 24).update 259 24).update 260 0).update 261 3
  let zero := ((((b.update 262 0).update 263 0).update 264 0).update 265 0).update 266 0
  let bad := (((zero.update 271 0).update 272 0).update 273 0).update 274 0
  let good := (((bad.update 275 (-2)).update 276 2).update 277 2).update 278 (-2)
  (((good.update 279 (-(2^128))).update 280 0).update 281 (-2)).update 282 2

theorem input (s : LinftySVP.Algorithm.Memory) : Input 258 264 267 283 X replies (entry s) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply, replies]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [entry, Finsupp.update_apply, X]
  · intro i
    fin_cases i <;> norm_num [entry, Finsupp.update_apply]
  · intro i j
    change Fin 6 at i
    fin_cases i <;> fin_cases j <;>
      norm_num [entry, Finsupp.update_apply] <;> rfl

theorem exact_width (s : LinftySVP.Algorithm.Memory) : measured (entry s) 258 264 267 3 2 6 = 129 := by
  have ih := input s
  have hx (i : Fin (3*2)) : LinftySVP.Algorithm.bits ((entry s) (258+i.val)) ≤ 129 := by
    rw [Edge.tableAt_iff_flat.mp ih.matrix i]
    fin_cases i <;> decide
  have hz (i : Fin (6*2)) : LinftySVP.Algorithm.bits ((entry s) (271+i.val)) ≤ 129 := by
    have table : TableAt (entry s) 271 (fun i : Fin 6 => (replies.get i).getD 0) := ih.replies
    rw [Edge.tableAt_iff_flat.mp table i]
    fin_cases i <;> decide
  apply le_antisymm
  · rw [measured_le]
    refine ⟨by decide, fun j hj => hx ⟨j,hj⟩, ?_, fun j hj => hz ⟨j,hj⟩⟩
    intro j hj
    rw [show (entry s) (264+j) = 0 from ih.target ⟨j,hj⟩]
    decide
  · have le := measured_le.mp (le_refl (measured (entry s) 258 264 267 3 2 6))
    have lo := le.2.2.2 8 (by decide)
    have value : entry s (267+2*2+8) = -(2^128) := ih.replies ⟨4,by decide⟩ 0
    rw [value] at lo
    exact (show 129 ≤ LinftySVP.Algorithm.bits (-(2^128) : ℤ) by decide).trans lo

/-- All scratch words, identity slots, score slots, and both adjacent guard
addresses are arbitrary. The nonprimitive signed winner is returned verbatim. -/
theorem signed (s : LinftySVP.Algorithm.Memory) :
    Runs (window 291 129 3 2) text (entry s) 1141 (writes 267 283 2 6) (fun y =>
      y 267 = 1 ∧ y 268 = 0 ∧ y 269 = 0 ∧ y 270 = 1 ∧
      y 283 = 576 ∧ y 284 = 585 ∧ y 285 = 0 ∧ y 286 = 0 ∧
      y 287 = 36 ∧ y 288 = 36 ∧ y 289 = 576*2^256 ∧ y 290 = 36 ∧
      y 33 = 4 ∧ y 220 = 36 ∧ y 50 = 2 ∧ y 53 = 275 ∧ y 275 = -2 ∧ y 276 = 2 ∧
      y 257 = s 257 ∧ y 291 = s 291) := by
  obtain ⟨y, path, res⟩ := exact_result (by decide) cleared independent (input s)
    (layout 129) (exact_width s).le (window_fits ..)
  have cache := res.cache
  have data := res.input.zs
  have win := res.index
  have ptr := res.ptr
  have val := res.value
  rw [index] at win ptr val
  rw [scores_eq] at val cache
  rw [all_rows] at data
  apply path.runs
  refine ⟨data 0 0,data 0 1,data 1 0,data 1 1,
    cache 0,cache 1,cache 2,cache 3,cache 4,cache 5,cache 6,cache 7,
    win,val,res.rank,ptr,data 4 0,data 4 1,?_,?_⟩
  · rw [path.frame 257 (by rw [mem_writes]; omega)]
    simp [entry,Finsupp.update_apply]
  · rw [path.frame 291 (by rw [mem_writes]; decide)]
    simp [entry,Finsupp.update_apply]

#print axioms exact_width
#print axioms signed
#print axioms cleared
#print axioms index
#print axioms selected
#print axioms missing
#print axioms input

end Boundary

end CVPRelease.ShortestRAM
