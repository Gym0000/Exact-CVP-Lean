import ExactCVP.ReleaseFlagBank
import ExactCVP.ReleaseProjectKernel
import ExactCVP.ReleasePivotFront

/-! # Feeding a runtime batch winner directly to the charged pivot builder -/
namespace CVPRelease.PivotTransition
open FlagImage (Budget Local Picked)
open FlagLayout (Bases)
open FlagBank (Before Current)
open Greedy (Tapes record replay winner)
open GramRebase (current pivotBlock)
open LinftySVP.Algorithm (State Program WellFormed)
open CVP.Parameters (Schedule Cost HasRate)
open InputBounds (W)
open Spec (Basis cvpBits)
open LinkRate (const_rate scale_rate rank_rate)

variable {m n : ℕ} {c : Schedule} {b : Budget} {A : Basis m n} {t : Fin m → ℚ}
  {i : Fin n} {a : Bases} {H S : Program} {s z u : State} {g : ProjectBatch.Parts}
  {x : Tapes n} {batch : SVPBoost.Tape (n-i.val)}

def work (pc n L cap : ℕ) :=
  let w := n + W L + cap + pc + 12
  148*w^16 + 4736*w^20

def growth (n : ℕ) := n+n*n+n*n

theorem work_rate {cap : Cost} (hc : HasRate cap 0) (pc : ℕ) :
    HasRate (fun n L => work pc n L (cap n L)) 0 := by
  have w := ((((rank_rate.add InputBounds.W_rate).add hc).add (const_rate pc)).add (const_rate 12))
  exact (scale_rate 148 (SvcRate.pow_rate w 16)).add (scale_rate 4736 (SvcRate.pow_rate w 20))

structure Output (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (i : Fin n) (a : Bases) (s u : State) (p : ℕ) : Prop where
  live : u.halted = false
  well : WellFormed u
  prior : Before a.free s.mem u.mem
  current : Current c (cvpBits A t).length (Twice.inputDen A t) a i.val
    (GramRebase.current A t x i.val) (GramScale.rhs A t) (replay A x i.val).change u.mem
  low : a.free ≤ p
  right : u.mem 202 = (p:ℤ)
  next : u.mem 239 = ((p+n*n:ℕ):ℤ)
  clean : Guest.Clean (p+n*n) u.mem
  block : Edge.TableAt u.mem p (pivotBlock A x i)
  fits : Edge.FitsTable (W (cvpBits A t).length) (pivotBlock A x i)

theorem recovered (full : LinearIndependent ℚ A.col)
    (data : FlagImage.resident c A t x i.val a s)
    (limit : a.free ≤ FlagImage.reached b.grow n (cvpBits A t).length i.val)
    (picked : Picked (ProjectBatch.pieces g) S b A t x i a s z batch)
    (here : Guest.Placed H z.pc (PivotFront.program z.pc)) :
    let L := (cvpBits A t).length
    ∃ u p, Local H z u (work (842+16*S.length) n L (FlagImage.top b.grow n L)) ∧
      u.pc = z.pc+224 ∧ Output c A t (record x i batch) i a s u p ∧
      p+n*n ≤ a.free+b.reserve n L+growth n := by
  intro L
  obtain ⟨F,src,low,high,above,sep,clean,rank,vec,mat,ptr,row⟩ := picked.chosen
  let xs := record x i batch
  let v := winner A xs i
  have ok := (Greedy.winner_safe A xs i full).1.ne
  have small (j : Fin (n-i.val)) : (v j).natAbs.size ≤ W L := by
    have h := ((InputBounds.input full t).step xs i).winnerFields j
    change 2*(v j).natAbs.size+2 ≤ W L at h
    omega
  have now := (FlagBank.current data).keep picked.kept.bank picked.kept.prior
  obtain ⟨u,k,out⟩ := PivotFront.release (i:=i) (P:=H) ok small now.bank.rank now.bank.index rank
    vec mat ptr above sep row clean picked.live here
  have pc := picked.pc.trans (ProjectBatch.update_entry ..)
  have top : F ≤ FlagImage.top b.grow n L := by
    have h : b.reserve n L ≤ b.grow n L := Nat.le_add_right ..
    have mul := Nat.mul_le_mul_right (b.grow n L) (show i.val+1 ≤ n+1 by omega)
    rw [Nat.succ_mul] at mul
    change F ≤ a.free+b.reserve n L at high
    change a.free ≤ FlagImage.start n L + i.val * b.grow n L at limit
    unfold FlagImage.top FlagImage.reached; omega
  have width : PivotFront.scale F n (W L) z.pc ≤
      n+W L+FlagImage.top b.grow n L+(842+16*S.length)+12 := by
    have hd := (Nat.size_le.mpr Nat.lt_two_pow_self : F.size ≤ F).trans top
    have hc := (Nat.size_le.mpr Nat.lt_two_pow_self : z.pc.size ≤ z.pc).trans pc.le
    unfold PivotFront.scale
    omega
  obtain ⟨_,_,tick,_,fee⟩ := PivotFront.polynomial F n (W L) z.pc
  have first := out.bound.trans (tick.trans (Nat.mul_le_mul_left 148 (Nat.pow_le_pow_left width 16)))
  have last := fee.trans (Nat.mul_le_mul_left 4736 (Nat.pow_le_pow_left width 20))
  let p := PivotFront.dst F (n-i.val)
  have prior : Before a.free s.mem u.mem :=
    Before.seq picked.kept.prior (fun j lo hi => out.below j (by omega) hi) low
  have next : Current c L (Twice.inputDen A t) a i.val (current A t xs i.val)
      (GramScale.rhs A t) (replay A xs i.val).change u.mem := by
    rw [GramRebase.current,Greedy.replay_record A x i batch le_rfl]
    exact (FlagBank.current data).keep
      (fun j l h => (out.header j l h).trans (picked.kept.bank j l h)) prior
  have all : Edge.TableAt u.mem p (pivotBlock A xs i) := by
    have h := out.matrix
    rw [out.dstReg,Int.toNat_natCast] at h
    exact h
  have delta := Nat.sub_le n i.val
  have sq := Nat.mul_le_mul delta delta
  refine ⟨u,p,⟨⟨_,first.trans (Nat.le_add_right ..),out.actual⟩,
    out.time.trans (Nat.add_le_add_left (last.trans (Nat.le_add_left ..)) _),out.live⟩,
    out.pc,⟨out.live,out.well,prior,next,?_,out.dstReg,out.next,out.clean,all,
      (GramRebase.raw_small t xs full i).1⟩,?_⟩
  · unfold p PivotFront.dst; omega
  · change F ≤ a.free+b.reserve n L at high
    unfold growth p PivotFront.dst
    omega

#print axioms work_rate
#print axioms recovered
end CVPRelease.PivotTransition
