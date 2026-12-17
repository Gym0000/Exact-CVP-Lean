import ExactCVP.ReleaseBlockVisit

/-! # Price of the whole visit and growth of the first unused address -/
namespace CVPRelease.BlockVisit
open LinftySVP.Algorithm CVP.Parameters
open CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors
open CVPRelease.Flow
open LinkRate (const_rate scale_rate rank_rate mul_zero_rate)

def address (B L len : ℕ) := 8*B + L + 16*len + 861

def overhead (w d B L len : ℕ) :=
  Incumbent.unitBound (address B L len) w * (14*d+45)

def factor (K w n d B L len : ℕ) :=
  PhysicalTile.factor K w n d B L len + overhead w d B L len

theorem factor_rate {w d B L : Cost} (K len : ℕ) (hw : HasRate w 0)
    (hd : HasRate d 0) (hb : HasRate B 0) (hl : HasRate L 0) :
    HasRate (fun n j => factor K (w n j) n (d n j) (B n j) (L n j) len) 0 := by
  have addr := (((scale_rate 8 hb).add hl).add (const_rate (16*len))).add (const_rate 861)
  have unit := ((const_rate 1).add (scale_rate 3 addr)).add
    (VoteRate.power_rate (((scale_rate 2 hw).add addr).add (const_rate 6)) 2)
  exact (PhysicalTile.factor_rate K len hw hd hb hl).add
    (mul_zero_rate unit ((scale_rate 14 hd).add (const_rate 45)))

variable {a b c n N d w K B L : ℕ} {l : FullTile.Locations} {H Z : Program}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c N} {s : State} {T : ℕ → ℕ}
    {ρ δ : ℝ} {sched : CVP.Parameters.Schedule} {q : Option (TripleIndex a b c)}

theorem update_bound (start : Start l J g w q s) (sizes : FullTile.Sizes a b c l.pad N d B)
    (pc : s.pc.size ≤ L) (Z : Program) :
    let paid := overhead w d B L Z.length
    (updateFee J l N (s.pc+(PhysicalTile.code s.pc Z).length)).fits ⟨paid,paid⟩ := by
  intro cost
  have loc := start.input.layout
  have x := (Nat.size_le_size ((Nat.le_add_right ..).trans loc.ex)).trans sizes.scratch
  have y := (Nat.size_le_size ((Nat.le_add_right ..).trans loc.ey)).trans sizes.scratch
  have z := (Nat.size_le_size ((Nat.le_add_right ..).trans loc.ez)).trans sizes.scratch
  have w0 : Incumbent.rowWidth J ≤ w :=
    Incumbent.rowWidth_le.mpr ⟨start.input.bounds.xs,start.input.bounds.ys,start.input.bounds.zs⟩
  have len := WalkFinish.sum_size s.pc (PhysicalTile.code s.pc Z).length
  rw [PhysicalTile.size] at len
  have le : (851 + 16*Z.length).size ≤ 851+16*Z.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have lim : Incumbent.addrWidth a b c d N l.x l.y l.z
      (s.pc+(PhysicalTile.code s.pc Z).length) ≤ address B L Z.length := by
    rw [Incumbent.addrWidth_eq,PhysicalTile.size,address]
    rcases sizes with ⟨_,_,_,_,_,_⟩
    omega
  have charge : Incumbent.unitBound (Incumbent.addrWidth a b c d N l.x l.y l.z
      (s.pc+(PhysicalTile.code s.pc Z).length)) (Incumbent.rowWidth J) ≤
      Incumbent.unitBound (address B L Z.length) w := by
    simp only [Incumbent.unitBound,Nat.pow_eq]
    gcongr
  have pos : 0 < Incumbent.unitBound (address B L Z.length) w :=
    by unfold Incumbent.unitBound; omega
  exact ⟨Nat.le_mul_of_pos_left _ pos,Nat.mul_le_mul_right _ charge⟩

theorem paid {g : Split.BlockId a b c (2^block n)}
    (fit : Fits sched ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (h : Start l J g w q s) (limits : FullTile.Sizes a b c l.pad (2^block n) d B)
    (pc : s.pc.size ≤ L) (site : Guest.Placed H s.pc (code s.pc Z)) :
    let bnd := factor K w n d B L Z.length * Meter.tile sched n
    let x := J.weights g
    ∃ μ : PMF (Exit (Option (Coord (2^block n)))), Segment H s bnd μ ∧
      μ.map Exit.value = Signed.law Z T h.input.pos x.ab x.bc x.ca ∧
      ∀ y ∈ μ.support, End Z s l J g h.input.pos q
        (total J g l Z T s.pc w) y ∧ y.ticks ≤ bnd ∧ y.state.time ≤ s.time+bnd ∧
          y.state.peak ≤ s.peak+2*bnd := by
  intro cost x
  obtain ⟨μ,seg,law,run⟩ := execute calls h site
  have work := PhysicalTile.bound fit rate h.input limits pc h.live
    (Compile.placed_left (show Guest.Placed H s.pc
      (PhysicalTile.code s.pc Z ++ Incumbent.code (s.pc+(PhysicalTile.code s.pc Z).length)) from site))
  have update := update_bound h limits pc Z
  have inc := Nat.le_mul_of_pos_right (overhead w d B L Z.length)
    (show 0 < Meter.tile sched n from Nat.two_pow_pos _)
  have bill : (total J g l Z T s.pc w).fits ⟨cost,cost⟩ := by
    unfold cost factor
    rw [Nat.add_mul]
    exact ⟨Nat.add_le_add work.1 (update.1.trans inc),Nat.add_le_add work.2 (update.2.trans inc)⟩
  refine ⟨μ,seg.weaken bill.1,law,?_⟩
  intro y hy
  have e := run y hy
  exact ⟨e,e.ticks.trans bill.1,e.clock.trans (Nat.add_le_add_left bill.2 _),
    e.peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 bill.2) _)⟩

#print axioms factor
#print axioms paid
end CVPRelease.BlockVisit
