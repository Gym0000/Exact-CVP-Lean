import ExactCVP.ReleaseRoundRateMeter

/-!
# Boundary checks for the numerical meter and physical table reader
-/
namespace CVPRelease.RoundRate.Boundary

open CVP.Parameters (Cost HasRate Schedule Fits alpha paper)
open LinftySVP.Algorithm (State Program Memory run)
open RoundImage (Branches)
open TrialFold (Fees)
open TrialTable.Boundary (ports fractions ports_ok inputs)

variable (b : Branches) (pc floor x y N : ℕ) (g : Fees) (w m n D H : ℕ)

/-- With no direct rows, even an arbitrarily long second list leaves
just initialization, the zero candidate and the closing dispatch. -/
theorem empty_left :
    let a := ShortBits.width (floor + g.fallback)
    frontier floor 0 y N g = floor + g.fallback ∧
    exactPrice b pc floor 0 y N g w m n D H =
      27 + (inspectAt b pc a w n + scoreAt b pc a w m n + finishAt b pc a w n) := by
  simp [frontier, exactPrice, total, feesAt]

/-- The direct skip remains payable when the paired suffix is empty. -/
theorem no_pairs (empty : y = 0 ∨ N = 0) :
    let top := floor + (x*g.direct + g.fallback)
    let a := ShortBits.width top
    let i := inspectAt b pc a w n
    let s := scoreAt b pc a w m n
    frontier floor x y N g = top ∧
    exactPrice b pc floor x y N g w m n D H =
      27 + (x*(i + (D + jumpAt b pc a + s)) + (i+s) + finishAt b pc a w n) := by
  rcases empty with rfl | rfl <;> simp [frontier, exactPrice, total, feesAt]

/-- The single fallback crosses a power of two. No charge is made for
the arbitrary close field of the growth record. -/
theorem carry (last : ℕ) :
    ShortBits.width 1023 = 10 ∧
    frontier 1023 0 7 128 ⟨123,456,1,last⟩ = 1024 ∧
    ShortBits.width (frontier 1023 0 7 128 ⟨123,456,1,last⟩) = 11 := by
  exact ⟨by decide, rfl, by change ShortBits.width 1024 = 11; decide⟩

/-- Even a quadratic exponent in an allowance contributes only its
binary width. No exponential rate for the numerical value is used. -/
def large (n L : ℕ) := Nat.pow 2 (n*n + L)

theorem large_width : HasRate (fun n L => ShortBits.width (large n L)) 0 := by
  simp only [large, ShortBits.width_eq, Nat.pow_eq, Nat.size_pow]
  exact ((LinkRate.mul_zero_rate LinkRate.rank_rate LinkRate.rank_rate).add
    LinkRate.length_rate).add (LinkRate.const_rate 1)

theorem large_growth {c : Schedule} {ρ δ : ℝ} (fit : Fits c ρ δ) :
    let lim : Limits := ⟨fun _ _ => 0, fun _ _ => 0, fun _ L => L,
      fun n L => ShortBits.width (large n L), fun _ _ => 0,
      fun n L => ShortBits.width (large n L), fun n _ => ShortBits.width n⟩
    HasRate (topBits c lim) 0 ∧ HasRate (price c lim b pc) (1-alpha c) := by
  intro lim
  have ok : Rates c lim := Rates.of_le (LinkRate.const_rate 0)
    (by linarith only [fit.margins.order.1, fit.margins.order.2, fit.gamma_bounds.2])
    (LinkRate.const_rate 0) (by linarith only [fit.gamma_bounds.2])
    LinkRate.length_rate large_width (LinkRate.const_rate 0) large_width
    (width_rate LinkRate.rank_rate)
  exact ⟨topBits_rate fit ok, price_rate fit ok b pc⟩

/-- Nonempty images for relocation tests. These are existing code
fragments. The test makes no claim that they implement trial calls. -/
def fixture : Branches := ⟨TurnWinner.initCode, TurnWinner.finishCode⟩

def images : Images := fun _ _ _ => fixture

theorem relocation :
    let pc := TrialTable.start []
    (RoundImage.program fixture pc).length = 108 ∧
    RoundImage.head pc = 4385 ∧ RoundImage.cold pc = 4418 ∧
    RoundImage.hot fixture pc = 4422 ∧ RoundImage.score fixture pc = 4424 ∧
    RoundImage.donePC fixture pc = 4490 ∧
    operandAt fixture pc 11 11 4 = 167 ∧ inspectAt fixture pc 11 11 4 = 691572 ∧
    jumpAt fixture pc 11 = 33 ∧ branchAt (RoundImage.head pc) 11 = 33 ∧
    scoreAt fixture pc 11 11 3 4 = 1021314 ∧ finishAt fixture pc 11 11 4 = 691670 := by
  intro pc
  rw [RoundImage.length]
  decide

/-- Two direct rows, one fallback, 256 paired visits. The nonzero close
field is deliberately much larger than any individual allocation. -/
theorem mixed :
    let pc := TrialTable.start []
    let growth : Fees := ⟨2,3,4,777⟩
    frontier 1041 2 1 128 growth = 1817 ∧
    exactPrice fixture pc 1041 2 1 128 growth 11 3 4 0 0 = 444329237 ∧
    exactPrice fixture pc 1041 2 1 128 growth 11 3 4 17 5 = 444330551 ∧
    444330551 = 444329237 + 2*17 + 256*5 := by decide

/-- Run the actual writer on the duplicate-fraction fixture with a
dirty destination, then meter the script it returned. Only the writer
runs here. The continuation is the real placed round image. -/
theorem duplicate_table (v : Memory) (time peak : ℕ) :
    let s : State := ⟨TrialGate.start [],ports (fractions v) 2 1,false,time,peak⟩
    let P := TrialTable.compile (body images) paper [] []
    let pc := TrialTable.start []
    let g : Fees := ⟨2,3,4,777⟩
    ∃ z, run P 5174 s = PMF.pure z ∧ Guest.Placed P z.pc (RoundImage.program fixture z.pc) ∧
      z.pc = pc ∧ s.mem 264 = -17 ∧ z.mem 151 = 259 ∧ z.mem 212 = 1041 ∧
      GridArgs.ratioAt z.mem 258 = GridArgs.ratioAt z.mem 260 ∧
      let rs := TurnTable.read z.mem
      let f := feesAt fixture pc (1817:ℕ).size 11 3 4 17 5
      (z.mem 212).toNat + (rs.map (TrialFold.fee g)).sum = 1817 ∧
      27 + ((rs.map (TrialFold.fee f)).sum + f.done) = 444330551 := by
  intro s P pc g
  obtain ⟨left,right,dirty⟩ := inputs v
  obtain ⟨args,free⟩ := ports_ok (fractions v) 2 1
  obtain ⟨z,path,law,xs,_⟩ := TurnTable.placed_arrays (x := s) (P := P)
    (by decide : 258 ≤ 264) args free
    (TurnTable.Resident.before left (by decide) (by decide))
    (TurnTable.Resident.before right (by decide) (by decide))
    rfl (TrialTable.table_site (body images) paper [] [])
  have out : TurnTable.Result 258 2 262 1 128 264 z.mem := path.out
  have atPC : z.pc = pc := path.pc.trans (TrialTable.skip [])
  refine ⟨z,law,?_,atPC,dirty,out.length,out.next,?_,?_⟩
  · rw [atPC]
    exact TrialTable.site (body images) paper [] []
  · have x0 := (GridRAM.pack_iff _).mp xs 0 (by decide)
    have x1 := (GridRAM.pack_iff _).mp xs 1 (by decide)
    change z.mem 258 = 2 ∧ z.mem 259 = 4 at x0
    change z.mem 260 = 1 ∧ z.mem 261 = 2 at x1
    norm_num [GridArgs.ratioAt_eq,x0.1,x0.2,x1.1,x1.2]
  · have paid := meter out g fixture pc 11 3 4 17 5
    have ptr : (z.mem 212).toNat = 1041 := by rw [out.next, Int.toNat_natCast]; rfl
    simp only [ptr, out.args.cold, out.args.hot, out.args.copies, Int.toNat_natCast] at paid ⊢
    have endAt : frontier 1041 2 1 128 g = 1817 := mixed.1
    rw [endAt] at paid
    obtain ⟨top,fee⟩ := paid
    exact ⟨top.symm, fee.symm.trans mixed.2.2.1⟩

end CVPRelease.RoundRate.Boundary
