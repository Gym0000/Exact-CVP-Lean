import ExactCVP.ReleasePhysicalTile

/-! # A full rectangle visit fits the same tile charge as the decision phase -/
namespace CVPRelease.PhysicalTile

open LinftySVP.Algorithm CVP.Parameters
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVPRelease.Flow
open LinkRate (const_rate scale_rate rank_rate mul_zero_rate)

def factor (K w n d B L len : ℕ) :=
  (184 + 920*Nat.pow (FullTile.scale w B L) 2)*(d+1) +
    SignedRAM.factor K (2*w+2+VerifyBlock.bitCount d) (block n+1) (2*B+4) (L+9) len

theorem factor_rate {w d B L : Cost} (K len : ℕ)
    (hw : HasRate w 0) (hd : HasRate d 0) (hb : HasRate B 0) (hl : HasRate L 0) :
    HasRate (fun n j => factor K (w n j) n (d n j) (B n j) (L n j) len) 0 := by
  have scale := (((scale_rate 2 hw).add (scale_rate 2 hb)).add hl).add (const_rate 12)
  have cost := (const_rate 184).add (scale_rate 920 (VoteRate.power_rate scale 2))
  have left := mul_zero_rate cost (hd.add (const_rate 1))
  have stride : HasRate (fun i j => VerifyBlock.bitCount (d i j)) 0 :=
    hd.mono (fun i j => by rw [VerifyBlock.bitCount_eq]; exact Nat.size_le.mpr Nat.lt_two_pow_self)
  have side : HasRate (fun n _ => block n + 1) 0 :=
    (rank_rate.add (const_rate 1)).mono fun n _ => Nat.add_le_add_right (Nat.div_le_self ..) 1
  exact left.add (SignedRAM.factor_rate (((scale_rate 2 hw).add (const_rate 2)).add stride)
    ((scale_rate 2 hb).add (const_rate 4)) (hl.add (const_rate 9)) side K len)

variable {a b c n d w K B L : ℕ} {l : FullTile.Locations} {H Z : Program} {s : State}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c (2^block n)} {T : ℕ → ℕ}
    {ρ δ : ℝ} {sched : CVP.Parameters.Schedule}

theorem bound (fit : Fits sched ρ δ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (input : FullTile.Input l w J g s.mem)
    (sizes : FullTile.Sizes a b c l.pad (2^block n) d B) (pc : s.pc.size ≤ L)
    (live : s.halted = false) (here : Guest.Placed H s.pc (code s.pc Z)) :
    let cost := factor K w n d B L Z.length * Meter.tile sched n
    (cap Z T s.pc a b c l.pad (2^block n) d w (ht J g)).fits ⟨cost,cost⟩ := by
  obtain ⟨t,f,_⟩ := FullTile.at_signed input live here
  have pc' : t.pc.size ≤ L+9 := by
    rw [f.next]
    have : (s.pc+232).size ≤ max s.pc.size 8 + 1 := WalkFinish.sum_size s.pc 232
    omega
  have charge := SignedRAM.covered fit rate f.result.resident sizes.base_size pc' Z
  rw [f.next] at charge
  have pre := FullTile.polynomial input.pos sizes pc w
  let u := FullTile.scale w B L
  let unit := (184+920*u^2)*(d+1)
  let start := FullTile.charge a b c l.pad (2^block n) d w s.pc
  have first : start.ticks ≤ unit * Meter.tile sched n := by
    refine pre.1.trans ?_
    change 184*(2^block n)^2*(d+1) ≤ _
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
      (SignedRAM.side_square sched n)
  have last : start.time ≤ unit * Meter.tile sched n := by
    refine pre.2.trans ?_
    change 920*(2^block n)^2*(d+1)*u^2 ≤ _
    rw [show 920*(2^block n)^2*(d+1)*u^2 = 920*u^2*(d+1)*(2^block n)^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
      (SignedRAM.side_square sched n)
  dsimp only [factor]
  rw [VerifyBlock.bitCount_eq,Nat.add_mul]
  exact ⟨Nat.add_le_add first charge.1,Nat.add_le_add last charge.2⟩

theorem paid (fit : Fits sched ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (input : FullTile.Input l w J g s.mem)
    (sizes : FullTile.Sizes a b c l.pad (2^block n) d B) (pc : s.pc.size ≤ L)
    (live : s.halted = false) (wf : WellFormed s) (here : Guest.Placed H s.pc (code s.pc Z)) :
    let cost := factor K w n d B L Z.length * Meter.tile sched n
    let x := J.weights g
    ∃ μ : PMF (Exit (Option (Coord (2^block n)))), Segment H s cost μ ∧
      μ.map Exit.value = Signed.law Z T input.pos x.ab x.bc x.ca ∧
      ∀ y ∈ μ.support, End Z s l J g ⟨cost,cost⟩ y := by
  intro cost x
  obtain ⟨μ,segment,law,_,all⟩ := physical calls input live wf here
  have h := bound fit rate input sizes pc live here
  exact ⟨μ,segment.weaken h.1,law,fun y hy => (all y hy).enlarge h⟩

#print axioms factor
#print axioms bound
#print axioms paid
end CVPRelease.PhysicalTile
