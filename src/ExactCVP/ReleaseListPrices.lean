import ExactCVP.ReleaseImageSingle
import ExactCVP.ReleaseRootFeeObserved

/-! # Pay for the list continuation at every possible raw return

The score width uses only arithmetic data. It has no dependence on the
caller's address, so the outer allocation can be chosen before the clock.
The sparse dictionary intervals advance the cursor by three times 2^n.
Their binary lengths, rather than the interval lengths, enter the clock.
-/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open RootFee (Mode depth allowance dataWidth)
open RootReturn (Data)
open Spec (Coeff)
open InputBounds (W)
open ReleaseImage (Location)
open LinkRate (const_rate scale_rate)
open SpineBudget (coefficients)

variable {m n L H g a pc B F : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {X E : Cost}
    {raw : List (Coeff n)}

structure Instance (j : Mode) (c : Schedule) (D : Data m n) (L : ℕ) : Prop
    extends ListData.Bounds c D L where
  split_eq : D.d = RootFee.depth c n j
  table_eq : D.a = RootFee.allowance c n j

def scalar (X E : Cost) : Cost := fun n L => W L + X n L + (E n L).size + 16

def digit : Cost := fun n L => 2*W L + coefficients n L + W L +
  (FinishRate.capLimit n L).size + 1

theorem digit_rate : HasRate digit 0 :=
  ((((scale_rate 2 InputBounds.W_rate).add SpineBudget.coefficients_rate).add
    InputBounds.W_rate).add (FinishRate.size_rate FinishRate.capLimit_rate)).add (const_rate 1)

theorem scalar_rate (hx : HasRate X 0) (he : HasRate (fun n L => (E n L).size) 0) :
    HasRate (scalar X E) 0 :=
  ((InputBounds.W_rate.add hx).add he).add (const_rate 16)

theorem ports (h : Location D H g a pc (X n L)) (_lo : H+14 ≤ B)
    (used : B+raw.length*n ≤ F) (cap : F ≤ H+E n L) :
    RootFee.Ports D H B F (pc+9537) (scalar X E n L) := by
  have begin := h.cursor
  have text := h.site
  have ptr := (Nat.size_le_size cap).trans (TrimRAM.size_sum H (E n L))
  have code := TrimRAM.size_sum pc 9537
  have len : Nat.size 9537 = 14 := by decide
  have within : X n L ≤ scalar X E n L := by unfold scalar;omega
  have last : F.size ≤ scalar X E n L := by unfold scalar;omega
  have first : H.size ≤ scalar X E n L := begin.trans within
  exact ⟨first,(Nat.size_le_size ((Nat.le_add_right ..).trans used)).trans last,last,
    by unfold scalar;omega,(Nat.size_le_size h.fields).trans first,
    (Nat.size_le_size h.matrix).trans first,(Nat.size_le_size h.target).trans first,
    (Nat.size_le_size h.moves).trans first⟩

namespace Instance
variable (h : Instance j c D L)
include h

theorem input (mem : raw ∈ (ListSpine.rawLaw D).support) :
    RootFee.Input j c dataWidth L D raw := by
  obtain ⟨count,width,_⟩ := h.toBounds.raw_variance mem
  refine ⟨h.split_eq,h.table_eq,h.rows,h.wire,h.fits,⟨h.xSize,h.ySize,h.bSize,h.qSize⟩,
    ?_,?_,width,h.moveWidth⟩
  · rw [← h.split_eq,← h.table_eq];exact count
  · rw [← h.split_eq];exact h.moveLength

theorem picker (mem : raw ∈ (ListSpine.rawLaw D).support) (B F : ℕ) :
    D.digits B F raw ≤ digit n L := by
  have out := h.input mem
  have lim := out.cap B F 0
  have d := (CorrPass.displacement_size (RootFee.call D B F raw 0).cap).trans
    (Nat.succ_le_succ (Nat.size_le_size lim))
  change max (2*(Spec.cvpBits D.A D.t).length)
    (CorrBatch.inputWidth raw D.us + (2*(RootFee.call D B F raw 0).cap+1).size) ≤ _
  have wire := h.wire
  have roots := out.signed
  have moves : FinishRate.rowWidth D.us ≤ W L := h.moveWidth
  rw [FinishRate.inputWidth_eq,digit]
  omega

theorem pay (loc : Location D H g a pc (X n L))
    (mem : raw ∈ (ListSpine.rawLaw D).support) (lo : H+14 ≤ B)
    (used : B+raw.length*n ≤ F) (cap : F ≤ H+E n L) :
    RootFee.cost j D H B F raw (pc+9537) ≤ RootFee.price j c (scalar X E) n L ∧
      RootFee.next j D B F raw ≤ H+(E n L+RootFee.room j c n L) := by
  have base := h.input mem
  have le : dataWidth n L ≤ scalar X E n L := by unfold dataWidth scalar;omega
  have est := (base.mono le).estimate (ports loc lo used cap)
  have inc := est.increase
  exact ⟨est.time,by omega⟩

end Instance

theorem hot (h : Instance .hot c D L) (loc : Location D H g a pc (X n L)) (E : Cost) :
    ListSpine.HotFee D H (E n L) (H+(E n L + RootFee.room .hot c n L))
      (RootFee.price .hot c (scalar X E) n L) pc :=
  fun _ mem _ _ lo used cap => h.pay loc mem lo used cap

theorem cold (h : Instance .cold c D L) (loc : Location D H g a pc (X n L)) (E : Cost) :
    ListSpine.ColdFee D H (E n L) (H+(E n L + RootFee.room .cold c n L))
      (RootFee.price .cold c (scalar X E) n L) (digit n L) pc := by
  intro raw mem B F lo used cap
  obtain ⟨time,space⟩ := h.pay loc mem lo used cap
  exact ⟨time,space,h.picker mem B F⟩

#print axioms digit_rate
#print axioms scalar_rate
#print axioms ports
#print axioms Instance.input
#print axioms Instance.picker
#print axioms Instance.pay
#print axioms hot
#print axioms cold
end CVPRelease.ListPrices
