import ExactCVP.ReleaseRootPrices
import ExactCVP.ReleaseListMeter
import ExactCVP.ReleaseRisePrice

/-! # A pure bound for the controller even before a physical state is chosen -/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open RootFee (Mode depth allowance exponent)
open RootReturn (Data)
open InputBounds (W)
open ListSpine (seed variance desc)
open ReleaseImage (Location)
open LinkRate (const_rate scale_rate rank_rate length_rate)
open RoundArena (Small)

variable {m n L H g a pc b grow : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {ρ δ : ℝ} {X E R : Cost}

def startWidth (X E : Cost) : Cost := fun n L =>
  W L + L + 132*n + X n L + (E n L).size + 16

def controller (b : ℕ) := 2*b + ListMeter.cacheBound b + 20

theorem startWidth_rate (hx : HasRate X 0) (he : Small E) : HasRate (startWidth X E) 0 :=
  ((((InputBounds.W_rate.add length_rate).add (scale_rate 132 rank_rate)).add hx).add he).add
    (const_rate 16)

theorem controller_rate (h : HasRate X 0) : HasRate (fun n L => controller (X n L)) 0 :=
  ((scale_rate 2 h).add (LayerPrice.expanded_rate (scale_rate 2 h))).add (const_rate 20)

namespace Instance
variable (h : Instance j c D L)
include h

theorem desc_width (loc : Location D H g a pc (X n L)) (E : Cost) :
    ListMeter.Descriptor D (startWidth X E n L) := by
  have w : W L ≤ startWidth X E n L := by unfold startWidth;omega
  have k : X n L ≤ startWidth X E n L := by unfold startWidth;omega
  have lim : L ≤ startWidth X E n L := by unfold startWidth;omega
  have cols := h.cols.trans lim
  have pos : ∀ i ≤ H, i.size ≤ startWidth X E n L :=
    fun i le => (Nat.size_le_size le).trans (loc.cursor.trans k)
  have moves := (Nat.size_le_size h.moveLength).trans (TurnTable.prod_size ..)
  rw [Nat.size_pow] at moves
  have size := Setup.size_self (W L)
  have depth := h.depth.2
  refine ListMeter.descriptor_iff.mpr ⟨(Setup.size_self _).trans (h.rows.trans lim),
    (Setup.size_self _).trans cols,pos _ loc.fields,pos _ loc.matrix,pos _ loc.target,
    pos _ loc.moves,?_,(Setup.size_self _).trans (depth.trans cols),
    (Setup.size_self _).trans (h.allowance.2.trans cols),h.xSize.trans w,h.ySize.trans w,
    (Twice.denominator_bits D.A D.t).trans (h.wire.trans w),h.bSize.trans w,h.qSize.trans w⟩
  unfold startWidth
  omega

theorem meter (loc : Location D H g a pc (X n L)) (E : Cost) :
    ListMeter.Bounds D H g a pc (E n L) (startWidth X E n L) := by
  let b := startWidth X E n L
  have cap : X n L ≤ b := by unfold b startWidth;omega
  have len : W L ≤ b := by unfold b startWidth;omega
  have wh : L ≤ b := by unfold b startWidth;omega
  exact ⟨h.desc_width loc E,h.cols.trans wh,
    (LayerPrice.DataFits.of_wire h.full D.t h.wire).mono (len.trans (by omega : b ≤ 2*b)),
    loc.cursor.trans cap,(Nat.size_le_size loc.columns).trans (loc.cursor.trans cap),
    (Nat.size_le_size loc.cache).trans (loc.cursor.trans cap),loc.site.trans cap,by unfold startWidth;omega⟩

theorem fields (meter : ListMeter.Bounds D H g a pc grow b) :
    RisePrice.Bounds (desc D H g a) (controller b) ∧
    (desc D H g a).fieldBits ≤ RisePrice.fields (controller b) := by
  let x := desc D H g a
  have le : b ≤ controller b := by unfold controller;omega
  have dim : m ≤ controller b := meter.data.ambient.trans (by unfold controller;omega)
  have front := ListMeter.firstFree_size D H g a
  have cs := meter.cursor
  have rank := (Setup.size_self n).trans meter.rank
  have width := meter.input h.full
  have initial : RisePrice.Bounds x (controller b) :=
    ⟨dim,meter.rank.trans le,meter.columnsPtr.trans le,meter.root.scale.trans le,
      meter.cachePtr.trans le,by unfold x controller;omega,
      width.trans (by unfold controller;omega)⟩
  have sc := SpineRise.schedule (LevelReuse.prepare D.A D.t) h.rank
    (p:=seed D) (s:=variance D) rfl
    (Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg D.A) h.spine.input.scale.positive)
    (NextNorm.seed_lengths (GramRebase.original D.A D.t) h.full (seed D))
  have first : x.fieldBits ≤ SpineRAM.fieldBound n (WindowStep.inputBits x.cache x.seed) :=
    RisePrice.fieldBits_of_schedule (x:=x) sc
  refine ⟨initial,first.trans ?_⟩
  have hn := initial.rank
  have hs := (Setup.size_self n).trans hn
  have hf := initial.data
  simp only [SpineRAM.fieldBound,RisePrice.fields,Nat.pow_eq]
  gcongr

theorem price (meter : ListMeter.Bounds D H g a pc grow b) (unit : ℕ) :
    ListSpine.price D H g a unit grow pc ≤
      ListMeter.Unit b + (unit+1)*RisePrice.poly (controller b) := by
  obtain ⟨control,fields⟩ := h.fields meter
  have limit := ListMeter.offset_size pc 285
  have pos : (pc+285).size ≤ controller b := by
    have := meter.position
    have : Nat.size 285 = 9 := by decide
    unfold controller;omega
  have len : AuxRequest.body.length.size ≤ controller b := by
    rw [AuxRequest.length,show (5075:ℕ).size = 13 by decide]
    unfold controller;omega
  exact meter.price_le h.full ((RiseLoop.cost_le ..).trans
    (RisePrice.budget_le control fields pos len unit))

end Instance

#print axioms startWidth_rate
#print axioms controller_rate
#print axioms Instance.desc_width
#print axioms Instance.meter
#print axioms Instance.fields
#print axioms Instance.price
end CVPRelease.ListPrices
