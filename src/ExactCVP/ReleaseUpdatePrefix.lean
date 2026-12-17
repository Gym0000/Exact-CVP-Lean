import ExactCVP.ReleaseUpdateRows

/-! # Composing the actual pivot builder with both packed products -/
namespace CVPRelease.Update
open LinftySVP.Algorithm (Program State WellFormed)
open FlagImage (Local Picked Budget)
open FlagLayout (Bases)
open FlagBank (Before Current)
open CVP.Parameters (Schedule Cost HasRate)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open GramRebase (current stageWidth rawWidth pivotBlock)
open UpdateRows (intermediate priorChange stepChange width_le)
open Greedy (Tapes replay record)
open Spec (Basis cvpBits)

variable {m n d p C I : ℕ} {A : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {H S : Program} {a : Bases} {i : Fin n} {s z u : State} {x : Tapes n}
  {b : Budget} {g : ProjectBatch.Parts} {batch : SVPBoost.Tape (n-i.val)}

theorem relax {B : ℕ} (h : Local H s z B) (le : B ≤ C) : Local H s z C := by
  obtain ⟨k,hk,path⟩ := h.run
  exact ⟨⟨k,hk.trans le,path⟩,h.time.trans (Nat.add_le_add_left le _),h.live⟩

theorem below {L : ℕ} (ha : a.free ≤ FlagImage.reached b.grow n L i.val) :
    a.free + b.grow n L ≤ FlagImage.top b.grow n L := by
  have upper := Nat.mul_le_mul_right (b.grow n L) (by omega : i.val+1 ≤ n+1)
  rw [Nat.succ_mul] at upper
  unfold FlagImage.top FlagImage.reached at *
  exact le_trans (Nat.add_le_add_right ha _) (by omega)

def firstCode (pc : ℕ) :=
  PivotFront.program pc ++ MulPhase.program false (pc+224)

def suffix (pc : ℕ) :=
  MulPhase.program true pc ++ CommitFlag.program (pc+129)

theorem prefix_length (pc : ℕ) : (firstCode pc).length = 351 := by
  rw [firstCode,List.length_append,PivotFront.length,MulPhase.length]; rfl

theorem suffix_length (pc : ℕ) : (suffix pc).length = 135 := by
  rw [suffix,List.length_append,MulPhase.length,CommitFlag.length]; rfl

def pivotSpace (n L : ℕ) := PivotTransition.growth n + MulPhase.growth L n

theorem pivotSpace_rate : HasRate pivotSpace 0 := by
  have square := mul_zero_rate rank_rate rank_rate
  have cells := mul_zero_rate (rank_rate.add (const_rate 1)) length_rate
  exact ((rank_rate.add square).add square).add (cells.add square)

def prefixFee (pc n L cap : ℕ) :=
  PivotTransition.work pc n L cap + MulPhase.stageCost L n (stageWidth L) cap (pc+224)

theorem prefix_rate {cap : Cost} (hc : HasRate cap 0) (pc : ℕ) :
    HasRate (fun n L => prefixFee pc n L (cap n L)) 0 :=
  (PivotTransition.work_rate hc pc).add (MulPhase.rate GramRebase.stage_rate hc (pc+224))

structure First (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (i : Fin n)
    (a : Bases) (s u : State) (d : ℕ) : Prop where
  low : a.free ≤ d
  before : Before a.free s.mem u.mem
  product : ∃ v, MulPhase.Output c (cvpBits A t).length (Twice.inputDen A t) a i.val d
    (intermediate t x i A) (GramScale.rhs A t) (priorChange x i A) v u

theorem first_mul (full : LinearIndependent ℚ A.col)
    (h : PivotTransition.Output c A t x i a s z p) (bound : p+n*n ≤ C)
    (loc : z.pc ≤ I) (site : Guest.Placed H z.pc (MulPhase.program false z.pc)) :
    ∃ u, Local H z u (MulPhase.stageCost (cvpBits A t).length n
          (stageWidth (cvpBits A t).length) C I) ∧
      u.pc = z.pc+127 ∧ First c A t x i a s u (p+n*n) := by
  have hm := (InputBounds.input full t).rows
  have small := (width_le (cvpBits A t).length).1
  obtain ⟨u,run,pc,done⟩ := MulPhase.apply_factor h.current false h.right h.next h.low
    le_rfl h.block h.clean (GramRebase.stage_small t x full i.val)
    (fun r j => (UpdateRows.old_width t x i full r j).trans small)
    (fun r j => (h.fits r j).trans small) h.live h.well site
  have fuel := MulPhase.uniform (n:=n) (w:=stageWidth (cvpBits A t).length) hm
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans bound) loc false
  have le := h.low.trans (Nat.le_add_right p (n*n))
  exact ⟨u,relax run fuel,pc,le,h.prior.seq done.below le,z,done⟩

theorem enter (full : LinearIndependent ℚ A.col) (data : FlagImage.resident c A t x i.val a s)
    (limit : a.free ≤ FlagImage.reached b.grow n (cvpBits A t).length i.val)
    (reserve : pivotSpace n (cvpBits A t).length ≤ b.reserve n (cvpBits A t).length)
    (picked : Picked (ProjectBatch.pieces g) S b A t x i a s z batch)
    (here : Guest.Placed H z.pc (firstCode z.pc)) :
    let L := (cvpBits A t).length
    let allowance := prefixFee (842+16*S.length) n L (FlagImage.top b.grow n L)
    ∃ u d, Local H z u allowance ∧ u.pc = z.pc+351 ∧
      First c A t (record x i batch) i a s u d ∧
      (MulPhase.next d m n).free ≤ a.free + b.reserve n L + pivotSpace n L := by
  intro L allowance
  change pivotSpace n L ≤ b.reserve n L at reserve
  unfold firstCode at here
  obtain ⟨v,p,run,atPC,ready,le⟩ :=
    PivotTransition.recovered full data limit picked (Compile.placed_left here)
  have site := Compile.placed_right here
  rw [PivotFront.length,← atPC] at site
  have shape := InputBounds.input full t
  have delta : MulPhase.growth m n ≤ MulPhase.growth L n := by
    have rows : m ≤ L := shape.rows
    unfold MulPhase.growth
    gcongr
  have size : (MulPhase.next (p+n*n) m n).free ≤ a.free+b.reserve n L+pivotSpace n L := by
    rw [MulPhase.end_eq,pivotSpace,← Nat.add_assoc]
    exact Nat.add_le_add le delta
  have cap : p+n*n ≤ FlagImage.top b.grow n L := by
    have upper := below limit
    rw [MulPhase.end_eq] at size
    unfold Budget.grow at upper
    change a.free + (b.reserve n L + b.reserve n L) ≤ _ at upper
    exact le_trans (by change p+n*n ≤ a.free + (b.reserve n L+b.reserve n L); omega) upper
  have base := picked.pc.trans (ProjectBatch.update_entry ..)
  have vpc : v.pc = 842+16*S.length+224 := by rw [atPC,base]
  obtain ⟨u,call,pc,done⟩ := first_mul full ready cap vpc.le site
  exact ⟨u,p+n*n,run.join call,by rw [pc,atPC],done,size⟩

#print axioms firstCode
#print axioms suffix
#print axioms enter
end CVPRelease.Update
