import ExactCVP.ReleaseKernelFeeWidths

/-!
# The shared rectangle site

Increasing the row dimension also increases the encoded width passed to the
signed solver. We compare the explicit prices, keeping the block rank fixed.
There is no monotonicity assumption on the solver clock.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Cost HasRate Schedule)
open LinftySVP.Algorithm (Program)
open GroupGate (Data)
open RectEnvelope (search controls localUnit projected address)
open GroupKernel (basics finish)

variable {n m d x y a b B A P F U V K len w pc : ℕ}
  {Z : Program} {D : Data m n}

theorem visit_rows_mono (hm : m ≤ d) :
    BlockVisit.factor K x n m B P len ≤ BlockVisit.factor K x n d B P len := by
  have bit : VerifyBlock.bitCount m ≤ VerifyBlock.bitCount d := by
    rw [VerifyBlock.bitCount_eq, VerifyBlock.bitCount_eq]
    exact Nat.size_le_size hm
  unfold BlockVisit.factor PhysicalTile.factor BlockVisit.overhead
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · gcongr
    · exact RectEnvelope.signed_mono (by gcongr) le_rfl le_rfl
  · gcongr

theorem search_mono (rows : m ≤ d) (words : x ≤ y) (addr : B ≤ A) :
    search K x n m B len ≤ search K y n d A len := by
  have bank : Arena.width B x ≤ Arena.width A y := by
    unfold Arena.width
    gcongr
  apply Nat.add_le_add
  · simp only [controls, ScheduleRAM.budget, Incumbent.unitBound, Nat.pow_eq]
    gcongr
  · exact (visit_rows_mono rows).trans (RectEnvelope.visit_mono words bank addr)

/-- Compare the complete setup, row recovery and physical search prices. -/
theorem localUnit_mono (rows : m ≤ d) (data : a ≤ b) (words : x ≤ y)
    (site : P ≤ U) (front : F ≤ V) :
    localUnit K Z n m a x P F ≤ localUnit K Z n d b y U V := by
  have addr : address n m P F Z.length ≤ address n d U V Z.length := by
    unfold address
    gcongr
  have proj : projected n a x ≤ projected n b y := by
    unfold projected
    gcongr
  unfold localUnit
  apply Nat.add_le_add
  · simp only [RectSetup.polynomial, RectSetup.unitBound, RecoverRows.overhead,
      RecoverRows.unitCost, Nat.pow_eq]
    gcongr
  · exact search_mono rows proj addr

/-- We have already priced the whole cursor, so this unit needs only its
bit bound. The formula never evaluates a solver or materializes a bank. -/
def rectangle (Z : Program) (K n A : ℕ) := localUnit K Z n A A A A A

theorem tile_le (h : Widths D Z w pc A) (K : ℕ) :
    GroupVisit.tileRate D Z K w (pc+806+2+884) (basics D w) ≤ rectangle Z K n A := by
  exact localUnit_mono h.rows h.words h.words
    (h.label _ (by unfold finish; omega)) h.cursor

theorem rectangle_rate (c : Schedule) (Z : Program) (K : ℕ)
    {N W : Cost} (hn : HasRate N 0) (hw : HasRate W 0) :
    HasRate (fun i j => rectangle Z K (N i j) (W i j)) 0 := by
  refine (RectEnvelope.unit_rate_of_rank c K Z hn hw hw hw hw hw).mono fun i j => ?_
  apply localUnit_mono le_rfl le_rfl le_rfl le_rfl
  rw [RectEnvelope.cursorBits_eq]
  omega

#print axioms rectangle
#print axioms search_mono
#print axioms localUnit_mono
#print axioms tile_le
#print axioms rectangle_rate

end CVPRelease.KernelFee
