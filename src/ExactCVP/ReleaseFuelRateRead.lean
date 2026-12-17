import ExactCVP.ReleaseFuelRateRetain

/-! # Reading tagged pairs back from their exact positions in a scan -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule cold hot labels table)
open Spec (Basis Coeff)
open ActualTags (queries tolerance)
open GridSolve (decode)

variable {m n L N P f g i j : ℕ} {A : Basis m n} {t : Fin m → ℚ} {sch : Schedule}
    {us : List (Coeff n)} {tags : Tags n} {site : ℕ → Site} {roots : ℕ → List (Coeff n)}
    {H : ℕ → Program} {x z : ℕ → State} {k F : ℕ → ℕ}

private theorem pair_index {α β : Type} (a b : α → β) (xs : List α) (hj : j < xs.length) :
    let ys := xs.flatMap fun x => [a x,b x]
    ys[2*j]? = some (a xs[j]) ∧ ys[2*j+1]? = some (b xs[j]) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      rw [Nat.mul_succ]
      exact ih hj'

theorem trial_at (tags : Tags n) (hj : j < (trials A sch).length) :
    let ug := (trials A sch)[j]
    let i := directCount A sch + 2*j
    turn A sch tags i = Slot.side ug.1 ug.2 (tags j) false ∧
    turn A sch tags (i+1) = Slot.side ug.1 ug.2 (tags j) true := by
  have h : j < (trials A sch).zipIdx.length := by simpa using hj
  have pair := pair_index (fun p => Slot.side p.1.1 p.1.2 (tags p.2) false)
    (fun p => Slot.side p.1.1 p.1.2 (tags p.2) true) (trials A sch).zipIdx h
  simp only [List.getElem_zipIdx,Nat.zero_add] at pair
  have len : ((scales A (cold sch n)).map (Slot.first (n := n))).length =
      directCount A sch := by rw [List.length_map,scales_length]; rfl
  have offset (l : ℕ) : turn A sch tags (directCount A sch+l) =
      (hotSlots A sch tags)[l]?.getD (.first (1,1)) := by
    rw [turn,slots,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
  intro ug i
  unfold i
  rw [Nat.add_assoc,offset,offset]
  exact ⟨congrArg (fun r : Option (Slot n) => r.getD (.first (1,1))) pair.1,
    congrArg (fun r : Option (Slot n) => r.getD (.first (1,1))) pair.2⟩

theorem Scan.draw (h : Scan A t sch us tags site roots N) (hi : i < N) :
    roots i ∈ (Slot.forest A t sch (turn A sch tags i)).support := by
  rw [turn,List.getElem?_eq_getElem (hi.trans_le h.length)]
  exact h.support i hi

theorem Scan.full_pair (h : N = (slots A sch tags).length) (hj : j < (trials A sch).length) :
    directCount A sch + 2*j + 1 < N := by
  rw [h,shape,hotCount]
  rw [trial_count] at hj
  unfold directCount
  rw [Nat.mul_comm 2 (repetitions sch n),← Nat.mul_assoc]
  rw [← Nat.mul_assoc] at hj
  omega

namespace Physical

variable (h : Physical sch n L P f g (calls A t sch us tags site roots) F N H x z k)
include h

theorem values (hi : i < N) :
    let slot := turn A sch tags i
    let xs := Slot.value A t sch us (roots i) slot
    TrimRAM.readRows n (z i).mem = xs ∧ (z i).mem 41 = (xs.length : ℤ) ∧
    Edge.TableAt (z i).mem ((z i).mem 218).toNat xs.get ∧
    ((z i).mem 218).toNat + xs.length*n ≤ ((z i).mem 248).toNat := by
  intro slot xs
  let c := calls A t sch us tags site roots i
  have p := h.paths i hi
  have eq : c.result = xs := Slot.result slot (site i)
  have data : Edge.TableAt (z i).mem ((z i).mem 218).toNat c.result.get := p.readback.2.2.2.1
  have len : (z i).mem 41 = (c.result.length : ℤ) := p.out.count
  have room := p.readback.2.2.2.2.2.2.2.2.1
  rw [len,Int.toNat_natCast] at room
  have dense : Edge.TableAt (z i).mem ((z i).mem 218).toNat xs.get := by
    exact (congrArg (fun ys : List (Coeff n) =>
      Edge.TableAt (z i).mem ((z i).mem 218).toNat ys.get) eq).mp data
  exact ⟨p.out.rows.trans eq,len.trans (congrArg (fun ys : List (Coeff n) =>
    (ys.length : ℤ)) eq),dense,by rw [← eq]; exact room⟩

theorem direct_support (scan : Scan A t sch us tags site roots N)
    (hi : i < N) (lt : i < directCount A sch) :
    ∃ u ∈ scales A (cold sch n), CleanList.choose A t (TrimRAM.readRows n (z i).mem) ∈
      (GridOrder.directLaw A t sch us (decode u)).support := by
  obtain ⟨u,hu,eq⟩ := first_at lt (hi.trans_le scan.length)
  have which : turn A sch tags i = .first u := by
    rw [turn,List.getElem?_eq_getElem (hi.trans_le scan.length),eq]; rfl
  refine ⟨u,hu,?_⟩
  rw [GridOrder.directLaw,← Slot.candidate, (h.values hi).1,← which]
  exact (PMF.mem_support_map_iff ..).mpr ⟨_,scan.draw hi,rfl⟩

/-- Two real, independently sized dense outputs of one tagged occurrence.
Any supported search response to their readbacks belongs to the exact
conditioned trial. No correctness or nonemptiness event is required. -/
theorem pair (scan : Scan A t sch us tags site roots N)
    (hj : j < (trials A sch).length) (both : directCount A sch + 2*j + 1 < N) :
    let ug := (trials A sch)[j]
    let i := directCount A sch + 2*j
    let w := tags j
    let Y := queries A t w
    let δ := tolerance sch n (decode ug.1)
    let r := decode ug.2
    let left := TrimRAM.readRows n (z i).mem
    let right := TrimRAM.readRows n (z (i+1)).mem
    left = ListProgram.finish A Y.1 r δ (hot sch n) (table n) 4 (us,roots i) ∧
    right = ListProgram.finish A Y.2 r δ (hot sch n) (table n) 4 (us,roots (i+1)) ∧
    (z i).mem 41 = (left.length : ℤ) ∧ (z (i+1)).mem 41 = (right.length : ℤ) ∧
    left.length ≤ 2^(table n + 18*hot sch n) ∧ right.length ≤ 2^(table n + 18*hot sch n) ∧
    ∀ (search : Warm.Search n PMF) out, out ∈ (search w left right).support →
      out ∈ (Warm.atTag A t (decode ug.1) r us RecPlan.fair sch search w).support := by
  intro ug i w Y δ r left right
  have hi : i < N := (Nat.lt_succ_self _).trans both
  obtain ⟨l,rgt⟩ := trial_at tags hj
  have a := (h.values hi).1
  have b := (h.values (i := i+1) both).1
  have L := scan.draw hi
  have R := scan.draw (i := i+1) both
  change turn A sch tags i = Slot.side ug.1 ug.2 w false at l
  change turn A sch tags (i+1) = Slot.side ug.1 ug.2 w true at rgt
  rw [l] at a L
  rw [rgt] at b R
  refine ⟨a,b,?_,?_,?_,?_,?_⟩
  · exact (h.values hi).2.1.trans (congrArg (fun ys : List (Coeff n) => (ys.length : ℤ))
      (h.values hi).1.symm)
  · exact (h.values both).2.1.trans (congrArg (fun ys : List (Coeff n) => (ys.length : ℤ))
      (h.values both).1.symm)
  · unfold left
    rw [a]
    exact (ListProgram.cap A Y.1 r δ (hot sch n) (table n) 4 (us,roots i)).1
  · unfold right
    rw [b]
    exact (ListProgram.cap A Y.2 r δ (hot sch n) (table n) 4 (us,roots (i+1))).1
  · intro search out found
    unfold left right at found
    rw [a,b] at found
    rw [← Slot.trial]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨_,L,(PMF.mem_support_bind_iff ..).mpr ⟨_,R,found⟩⟩

end Physical

#print axioms trial_at
#print axioms Scan.full_pair
#print axioms Physical.values
#print axioms Physical.direct_support
#print axioms Physical.pair

end CVPRelease.FuelRate
