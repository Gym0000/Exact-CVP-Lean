import ExactCVP.ReleaseRectEnvelopeSpace

/-!
# The placed search factor at upper bounds on word lengths

Monotonicity is used only for explicit integer prices. In particular
the guest clock does not occur as an argument of any comparison here.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Cost HasRate)
open LinftySVP.Algorithm (Program addressBits)
open ScheduleRAM (budget indexWidth)
open LinkRate (const_rate scale_rate mul_zero_rate)
open VoteRate (power_rate)

variable {x y B A p P K n m len : ℕ}

theorem signed_mono {s : ℕ} (words : x ≤ y) (bank : B ≤ A) (site : p ≤ P) :
    SignedRAM.factor K x s B p len ≤ SignedRAM.factor K y s A P len := by
  simp only [SignedRAM.factor, Nat.pow_eq]
  apply Nat.add_le_add
  · gcongr
  · exact CyclePrice.coefficient_mono le_rfl words le_rfl (by gcongr) (by gcongr) le_rfl

theorem visit_mono (words : x ≤ y) (bank : B ≤ A) (site : p ≤ P) :
    BlockVisit.factor K x n m B p len ≤ BlockVisit.factor K y n m A P len := by
  unfold BlockVisit.factor PhysicalTile.factor
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · simp only [FullTile.scale, Nat.pow_eq]
      gcongr
    · exact signed_mono (by gcongr) (by gcongr) (by gcongr)
  · simp only [BlockVisit.overhead, BlockVisit.address, Incumbent.unitBound, Nat.pow_eq]
    gcongr

/-- The prologue, iteration bookkeeping, test, jump and final extraction.
A bounds both the data address widths and the relocated PC widths. -/
def controls (r A : ℕ) :=
  (budget 24 (8*A)).time + (budget 8 (3*A)).time +
    ((budget 5 (indexWidth 0 0 0 + (3*A + Arena.width A r))).time +
      (9 + A + indexWidth 0 0 0)) + 3*A + Incumbent.unitBound (A+10) 0 * 6 + 45

/-- Includes the physical guest code and the incumbent update. -/
def search (K r n m A len : ℕ) :=
  controls r A + BlockVisit.factor K r n m (Arena.width A r) A len

theorem controls_le {Z : Program} (words : x ≤ y) (sizes : B ≤ A)
    (site : (p + 24).size ≤ A) (stop : (Rectangle.stop (p+24) Z).size ≤ A) :
    Rectangle.controls x B p Z ≤ controls y A := by
  simp only [Rectangle.controls, Rectangle.afterCap, controls, Incumbent.finishBudget,
    VerifyBlock.bitCount_eq, Incumbent.unitBound, budget, Arena.width, Nat.pow_eq]
  change addressBits (p+24) ≤ A at site
  change addressBits (Rectangle.stop (p+24) Z) ≤ A at stop
  gcongr

theorem factor_le {Z : Program} (words : x ≤ y) (sizes : B ≤ A)
    (site : (p + 24).size ≤ A) (visit : (p + 24 + 8).size ≤ A)
    (stop : (Rectangle.stop (p+24) Z).size ≤ A) :
    Rectangle.factor K x n m B p Z ≤ search K y n m A Z.length := by
  have arena : Arena.width B x ≤ Arena.width A y := by unfold Arena.width; gcongr
  exact Nat.add_le_add (controls_le words sizes site stop) (visit_mono words arena visit)

theorem controls_rate {R A : Cost} (hr : HasRate R 0) (ha : HasRate A 0) :
    HasRate (fun n j => controls (R n j) (A n j)) 0 := by
  have reg {W : Cost} (t : ℕ) (hw : HasRate W 0) :
      HasRate (fun n j => (budget t (W n j)).time) 0 :=
    mul_zero_rate ((const_rate 28).add (power_rate (hw.add (const_rate 12)) 2)) (const_rate t)
  have pre := (reg 24 (scale_rate 8 ha)).add (reg 8 (scale_rate 3 ha))
  have idx := const_rate (indexWidth 0 0 0)
  have tail := (reg 5 (idx.add ((scale_rate 3 ha).add (Arena.width_rate ha hr)))).add
    (((const_rate 9).add ha).add idx)
  have endPC := ha.add (const_rate 10)
  have finish := mul_zero_rate (((const_rate 1).add (scale_rate 3 endPC)).add
    (power_rate (((const_rate (2*0)).add endPC).add (const_rate 6)) 2)) (const_rate 6)
  exact (((pre.add tail).add (scale_rate 3 ha)).add finish).add (const_rate 45)

theorem search_rate {R M A : Cost} (K len : ℕ) (hr : HasRate R 0)
    (hm : HasRate M 0) (ha : HasRate A 0) :
    HasRate (fun n j => search K (R n j) n (M n j) (A n j) len) 0 :=
  (controls_rate hr ha).add (BlockVisit.factor_rate K len hr hm (Arena.width_rate ha hr) ha)

#print axioms controls
#print axioms search
#print axioms signed_mono
#print axioms visit_mono
#print axioms controls_le
#print axioms factor_le
#print axioms controls_rate
#print axioms search_rate

end CVPRelease.RectEnvelope
