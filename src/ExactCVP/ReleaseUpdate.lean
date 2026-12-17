import ExactCVP.ReleaseUpdateSize

/-!
# Complete deterministic update after the adaptive projected SVP batch

No rank, pivot, cache, transformation, or repetition count is compiled
into this fragment. The address budget sums the actual reservations.
-/
namespace CVPRelease.Update
open LinftySVP.Algorithm (Program State)
open FlagLayout (Bases)
open FlagImage (Local Budget)
open CVP.Parameters (Schedule HasRate Cost)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open Greedy (Tapes replay record)
open Spec (Basis cvpBits)

def program (pc : ℕ) := firstCode pc ++ (inner (pc+351) ++ suffix (pc+625))

theorem length (pc : ℕ) : (program pc).length = 760 := by
  rw [program,List.length_append,List.length_append,prefix_length,inner_length,suffix_length]

def space (n L : ℕ) :=
  pivotSpace n L + cacheSpace n L + n*n + n + MulPhase.growth L n

def ceiling : Cost := ProjectBatch.ceiling space

def price (S : Program) : Cost := fun n L =>
  let pc := 842+16*S.length
  prefixFee pc n L (ceiling n L) + innerFee (pc+351) n L (ceiling n L) +
    suffixFee (pc+625) n L (ceiling n L)

def plan (c : Schedule) (S : Program) := ProjectBatch.budget c space (price S)

theorem space_rate : HasRate space 0 := by
  have square := mul_zero_rate rank_rate rank_rate
  have matrix := mul_zero_rate (rank_rate.add (const_rate 1)) length_rate
  exact ((((pivotSpace_rate.add cacheSpace_rate).add square).add rank_rate).add (matrix.add square))

theorem ceiling_rate : HasRate ceiling 0 := by
  have h := ProjectBatch.extra_rate.add space_rate
  exact FlagImage.top_rate (h.add h)

theorem price_rate (S : Program) : HasRate (price S) 0 := by
  let pc := 842 + 16*S.length
  have middle := (cacheFee_rate ceiling_rate (pc+351)).add
    (passFee_rate ceiling_rate (pc+351+183))
  exact ((prefix_rate ceiling_rate pc).add middle).add (suffix_rate ceiling_rate (pc+625))

variable {n m L d : ℕ} {b : Budget} {a : Bases} {i : Fin n} {c : Schedule}
  {S H : Program} {A : Basis m n} {t : Fin m → ℚ} {g : ProjectBatch.Parts}

def finalLoc (d m n : ℕ) :=
  MulPhase.next (factorBase (MulPhase.next d m n) m n+n*n+n) m n

theorem reserve (c : Schedule) (S : Program) (n L : ℕ) :
    space n L ≤ (plan c S).reserve n L := Nat.le_add_left ..

theorem final_bound (h : b = plan c S) (hm : m ≤ L)
    (hi : (MulPhase.next d m n).free ≤ a.free+b.reserve n L+pivotSpace n L) :
    (finalLoc d m n).free ≤ a.free+b.grow n L := by
  have cost := cache_le hm (MulPhase.next d m n) n
  have le : MulPhase.growth m n ≤ MulPhase.growth L n := by unfold MulPhase.growth; gcongr
  have room : space n L ≤ b.reserve n L := by rw [h]; exact reserve c S n L
  rw [finalLoc,MulPhase.end_eq]
  unfold Budget.grow
  unfold space at room
  omega

theorem update (defn : g.update = program) (full : LinearIndependent ℚ A.col) :
    ProjectBatch.Update g H S c (plan c S) A t := by
  intro x i a s z batch old cap picked location
  let L := (cvpBits A t).length
  let b := plan c S
  let pc := 842+16*S.length
  have zpc : z.pc = pc := picked.pc.trans (ProjectBatch.update_entry ..)
  rw [defn,program] at location
  have right := Compile.placed_right location
  rw [prefix_length] at right
  have first : Guest.Placed H z.pc (firstCode z.pc) := by
    rw [zpc]; exact Compile.placed_left location
  have fit : pivotSpace n L ≤ b.reserve n L :=
    (show pivotSpace n L ≤ space n L by unfold space;omega).trans (reserve ..)
  obtain ⟨u,d,pre,pc1,state,limit⟩ := enter full old cap fit picked first
  rw [zpc] at pc1
  let loc := MulPhase.next d m n
  let f := factorBase loc m n
  have hd := final_bound (a:=a) (b:=b) (c:=c) (S:=S) rfl (InputBounds.input full t).rows limit
  have height : (finalLoc d m n).free ≤ ceiling n L := hd.trans (below cap)
  have pay : f ≤ ceiling n L := by
    rw [finalLoc,MulPhase.end_eq] at height
    exact le_trans (Nat.le_add_right f (n*n))
      ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans height))
  have middle : Guest.Placed H u.pc (inner u.pc) := by rw [pc1]; exact Compile.placed_left right
  obtain ⟨v,mid,pc2,ready⟩ := inner_run full state pay middle
  have midPC : v.pc = pc+625 := by rw [pc2,pc1]
  have last := Compile.placed_right right
  rw [inner_length,show 842+16*S.length+351+274 = pc+625 from rfl,← midPC] at last
  obtain ⟨w,post,pc3,stored⟩ := close full old ready height last
  rw [midPC] at post pc3
  rw [pc1] at mid
  refine ⟨w,finalLoc d m n,(pre.join mid).join post,?_,stored,hd⟩
  rw [defn,length,pc3]

#print axioms program
#print axioms price_rate
#print axioms update
end CVPRelease.Update
