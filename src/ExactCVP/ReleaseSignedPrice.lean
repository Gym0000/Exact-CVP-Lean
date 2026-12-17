import ExactCVP.ReleaseSignedRAM
import ExactCVP.ReleaseMeter

/-!
# Uniform overhead of an actual signed block

Only the bit widths of the original addresses occur in the polynomial
factor. An encountered height need not be typical, and the guest time
need not be monotone in its input side.
-/
namespace CVPRelease.SignedRAM
open LinftySVP.Algorithm CVP.Parameters
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVPRelease.Flow
open LinkRate (const_rate scale_rate)
open scoped ENNReal

def factor (K w s b l len : ℕ) :=
  let u := w+s+b+l+6
  216*u + 34560*Nat.pow u 3 +
    CyclePrice.coefficient K w s (b+3*w+9*s+43) (l+10) len

theorem factor_rate {w b l s : Cost} (hw : HasRate w 0) (hb : HasRate b 0)
    (hl : HasRate l 0) (hs : HasRate s 0) (K len : ℕ) :
    HasRate (fun i L => factor K (w i L) (s i L) (b i L) (l i L) len) 0 := by
  have u := (((hw.add hs).add hb).add hl).add (const_rate 6)
  have first := (scale_rate 216 u).add (scale_rate 34560 (VoteRate.power_rate u 3))
  have f := ((hb.add (scale_rate 3 hw)).add (scale_rate 9 hs)).add (const_rate 43)
  exact first.add (CyclePrice.coefficient_rate (const_rate K) hw hs f
    (hl.add (const_rate 10)) (const_rate len))

theorem side_square (c : CVP.Parameters.Schedule) (n : ℕ) :
    (2^block n)^2 ≤ Meter.tile c n := by
  rw [Meter.tile,Nat.pow_eq,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.div_le_self (block n) c.h; omega)

variable {n w b l src base : ℕ} {H Z : Program} {T : ℕ → ℕ}
    {K : ℕ} {δ ρ : ℝ} {c : CVP.Parameters.Schedule}
    {A B C : Edge (2^block n)} {s : State}

theorem covered (fit : Fits c ρ δ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (input : Dock.Resident src base w A B C s.mem) (hb : base.size ≤ b)
    (hl : s.pc.size ≤ l) (Z : Program) :
    let h := height (encode A B C)
    let cost := factor K w (block n+1) b l Z.length * Meter.tile c n
    (price Z T s.pc base (2^block n) w h).fits ⟨cost,cost⟩ := by
  intro h cost
  let N := 2^block n
  have dim : N.size = block n + 1 := Nat.size_pow
  have raw := Dock.polynomial input.pos hb hl w
  rw [Dock.scale_eq,Nat.size_pow] at raw
  have low : 258 ≤ base := by have := input.high; have := input.ordered; omega
  have layout := Dock.layout low N h
  have step : h ≤ TilePrice.heightBound w (block n+1) := by
    rw [← dim]
    exact TilePrice.height_encode_le input.fa input.fb input.fc
  have high : (Dock.bank base N h).size ≤ b+3*w+9*(block n+1)+43 := by
    have inc := Dock.bank_size base N h
    have hh := Setup.size_self h
    unfold TilePrice.heightBound at step
    omega
  have pc : (s.pc+262).size ≤ l+10 := by
    have hs : (s.pc+262).size ≤ max s.pc.size 9 + 1 := WalkFinish.sum_size s.pc 262
    omega
  have guest := CyclePrice.blockCharge_fits Z rate
    (show 0 < c.h by have := fit.hmin; omega) fit.theta_bounds.2.1.le high pc step layout
  let u := w+(block n+1)+b+l+6
  let boot := (216*u + 34560*u^3)*Meter.tile c n
  have row := side_square c n
  have f : (Dock.charge base N w s.pc).ticks ≤ boot := by
    refine raw.1.trans ?_
    calc
      _ = 216*u*N^2 := by unfold u N; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right ..) row
  have t : (Dock.charge base N w s.pc).time ≤ boot := by
    refine raw.2.trans ?_
    calc
      _ = 34560*u^3*N^2 := by unfold u N; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left ..) row
  have split : cost = boot + CyclePrice.blockCharge K w n (b+3*w+9*(block n+1)+43)
      (l+10) Z.length c.h := by
    unfold cost factor
    dsimp only
    rw [Nat.add_mul]
    rfl
  rw [split]
  exact ⟨Nat.add_le_add f guest.1,Nat.add_le_add t guest.2⟩

theorem execute (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (input : Dock.Resident src base w A B C s.mem) (hb : base.size ≤ b)
    (hl : s.pc.size ≤ l) (live : s.halted = false) (wf : WellFormed s)
    (here : Guest.Placed H s.pc (code s.pc Z)) :
    let h := height (encode A B C)
    let cost := factor K w (block n+1) b l Z.length * Meter.tile c n
    let best := decode input.pos (minimum (encode A B C) 0)
    ∃ μ : PMF (Exit (Option (Coord (2^block n)))),
      Segment H s cost μ ∧ μ.map Exit.value = Signed.law Z T input.pos A B C ∧
      (∀ y ∈ μ.support, End Z T s base w h y ∧
        y.ticks ≤ cost ∧ y.state.time ≤ s.time + cost ∧ y.state.peak ≤ s.peak + 2*cost) ∧
      Walk.First A B C best ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | BlockABI.observe _ y.state.mem = some best} := by
  intro h cost best
  have pay := covered fit rate input hb hl Z
  obtain ⟨μ,seg,law,_,all,first,hit,_⟩ := physical calls input live wf here
  refine ⟨μ,seg.weaken pay.1,law,?_,first,hit.trans
    (μ.toOuterMeasure.mono (fun _ hy => hy.2))⟩
  intro y hy
  have done := all y hy
  have time : y.state.time ≤ s.time+cost := done.time.trans (Nat.add_le_add_left pay.2 _)
  exact ⟨done,done.ticks.trans pay.1,time,done.peak.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add'.mpr time)) _)⟩

#print axioms factor
#print axioms covered
#print axioms execute
end CVPRelease.SignedRAM
