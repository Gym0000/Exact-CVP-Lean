import ExactCVP.ReleaseRisePriceFields

/-! # The entire controller price at any absolute placement -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program addressBits State)
open SmallDispatch (branchFee)

variable {m n b pc unit : ℕ} {x : Input m n} {entry : State} {body : Program}

/-- Every code address through fall-through fits, including both dispatch targets. -/
theorem pc_le (hp : pc.size ≤ b) (hl : body.length.size ≤ b) :
    (donePC body pc).size ≤ b+9 := by
  have sm := ScalarBounds.size_add (hp.trans (Nat.le_add_right b 7))
    ((show Nat.size 77 ≤ 7 by decide).trans (Nat.le_add_left 7 b))
  rw [return_address, program_length, ← Nat.add_assoc]
  exact ScalarBounds.size_add sm (hl.trans (Nat.le_add_right ..))

theorem address_le (w : Bounds x b) (hp : pc.size ≤ b) (hl : body.length.size ≤ b) :
    SpineRise.address x.d n (header pc + 70) ≤ 3*b+25 := by
  have addr := (Nat.size_le_size (show header pc + 70 ≤ donePC body pc by
    unfold donePC back slot; omega)).trans (pc_le hp hl)
  have size := (Setup.size_self n).trans w.rank
  have := w.records
  rw [SpineRise.address_eq]
  omega

def workBits (b : ℕ) :=
  2*fields b + 2*b + 24*(b+2) + Nat.pow (b+2) 3 + 24*Nat.pow (b+2) 4 + 32

def readSteps (b : ℕ) := 54 + 7*(b+2) + 6*(24*Nat.pow (b+2) 4)

def jumpPrice (b : ℕ) := 9 + (b+9) + b

def scanPrice (b : ℕ) :=
  (1 + 3*(3*b+25) + Nat.pow (workBits b + (3*b+25) + 3) 2)*readSteps b + jumpPrice b

def bootPrice (b : ℕ) := (28 + Nat.pow (b+12) 2)*4

/-- One boot, at most b auxiliary scans and one final scan.
Only binary lengths enter from data and instruction addresses. -/
def poly (b : ℕ) := bootPrice b + (b+1)*(scanPrice b + jumpPrice b + 2)

theorem work_le (hn : n ≤ b) (hf : x.fieldBits ≤ fields b) :
    SpineRise.width n x.fieldBits ≤ workBits b := by
  have hs := (Setup.size_self n).trans hn
  simp only [SpineRise.width, SpineRise.depthBound, SpineRise.lengthBound,
    ScalarBounds.bits_eq_size, workBits, Nat.pow_eq]
  gcongr

theorem steps_le (hn : n ≤ b) : SpineRise.stepBound n ≤ readSteps b := by
  have hs := (Setup.size_self n).trans hn
  simp only [SpineRise.stepBound, SpineRise.depthBound, SpineRise.lengthBound,
    ScalarBounds.bits_eq_size, readSteps, Nat.pow_eq]
  gcongr

theorem scan_le (w : Bounds x b) (hf : x.fieldBits ≤ fields b)
    (hp : pc.size ≤ b) (hl : body.length.size ≤ b) :
    scanCost x pc ≤ scanPrice b := by
  have ha := address_le w hp hl
  have hw := work_le w.rank hf
  have ht := steps_le w.rank
  have hs : addressBits (slot pc) ≤ b+9 := (Nat.size_le_size (show slot pc ≤ donePC body pc by
    unfold donePC back; omega)).trans (pc_le hp hl)
  have hn := (Setup.size_self n).trans w.rank
  simp only [scanCost, SpineRise.timeBound, ReverseRAM.charge, scanPrice, branchFee,
    jumpPrice, Nat.pow_eq]
  gcongr

theorem jump_le {dst : ℕ} (w : Bounds x b) (hd : dst.size ≤ b+9) :
    branchFee dst (cursorBits x unit) ≤ jumpPrice b + unit := by
  have := w.first
  change addressBits dst ≤ b+9 at hd
  unfold branchFee cursorBits jumpPrice
  omega

theorem linear (a t : ℕ) : a + 2*t ≤ (t+1)*(a+2) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm t 2]
  omega

theorem budget_le (w : Bounds x b) (hf : x.fieldBits ≤ fields b)
    (hp : pc.size ≤ b) (hl : body.length.size ≤ b) (unit : ℕ) :
    budget x body unit pc ≤ (unit+1)*poly b := by
  have start : bootCost x.firstFree ≤ (unit+1)*bootPrice b := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos unit))
    change (28 + Nat.pow (x.firstFree.size + 12) 2)*4 ≤ _
    have := w.first
    simp only [bootPrice, Nat.pow_eq]
    gcongr
  have ret := pc_le hp hl
  have loop := (Nat.size_le_size (show header pc ≤ donePC body pc by
    unfold donePC back slot; omega)).trans ret
  have a := scan_le w hf hp hl
  have c := jump_le (unit:=unit) w loop
  have d := jump_le (unit:=unit) w ret
  let price := scanPrice b + jumpPrice b + 2
  have step : turnCost x unit pc ≤ (unit+1)*price := by
    refine le_trans ?_ (linear (scanPrice b + jumpPrice b) unit)
    unfold turnCost
    omega
  have last : finishCost x body unit pc ≤ (unit+1)*price := by
    refine le_trans ?_ (linear (scanPrice b + jumpPrice b) unit)
    unfold finishCost
    omega
  calc
    _ ≤ (unit+1)*bootPrice b + b*((unit+1)*price) + (unit+1)*price :=
      Nat.add_le_add (Nat.add_le_add start (Nat.mul_le_mul w.rank step)) last
    _ = (unit+1)*poly b := by
      change _ = (unit+1)*(bootPrice b + (b+1)*price)
      ring

/-- The actual number of frames determines the left side. No split test,
bound on unit, or placement of an auxiliary program is needed here. -/
theorem cost_le (h : Start x entry) (a : CacheFor x) (w : Bounds x b)
    (hp : pc.size ≤ b) (hl : body.length.size ≤ b) (unit : ℕ) :
    RiseLoop.cost x body unit pc ≤ (unit+1)*poly b :=
  (RiseLoop.cost_le ..).trans (budget_le w (fields_le h a w) hp hl unit)

#print axioms workBits
#print axioms readSteps
#print axioms jumpPrice
#print axioms scanPrice
#print axioms bootPrice
#print axioms poly
#print axioms pc_le
#print axioms budget_le
#print axioms cost_le
end CVPRelease.RisePrice
