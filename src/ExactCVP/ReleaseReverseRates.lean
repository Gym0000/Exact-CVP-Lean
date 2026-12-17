import ExactCVP.ReleaseReverseWidth

/-! # Close the one-slot budget on the actual popped job -/
namespace CVPRelease.ListPrices
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost)
open RootFee (Mode)
open RootReturn (Data)
open ListSpine (desc Descent)
open ReleaseImage (Location)
open RiseLoop (free base Request)
open SpineLaw (Table)

variable {m n L H g a pc b grow i unit : ℕ} {D : Data m n} {P : Program}
    {c : Schedule} {j : Mode} {W G : Cost} {s u v : State}
    {hi : i+1 < (desc D H g a).frames.length} {xs : Table}

theorem initial (h : Instance j c D L) (loc : Location D H g a pc (W n L))
    (P : Program) (G : Cost) :
    let w := incoming P W G n L
    D.width ≤ w ∧ H.size ≤ w ∧ (pc+285).size ≤ w ∧ (G n L).size ≤ w ∧
      P.length.size ≤ w ∧ bits (Twice.inputDen D.A D.t:ℤ) ≤ w := by
  intro w
  have desc := h.desc_width loc G
  have hd := desc.width
  have hw := desc.scale
  have cursor := loc.cursor
  have pos := loc.site
  have next := ListMeter.offset_size pc 285
  have : (285:ℕ).size = 9 := by decide
  have small : W n L ≤ startWidth W G n L := by unfold startWidth;omega
  have growth : (G n L).size ≤ startWidth W G n L := by unfold startWidth;omega
  unfold w incoming
  omega

theorem components (h : Instance j c D L) (loc : Location D H g a pc (W n L))
    (down : Descent D H g a P s v) (atSite : v.pc = pc+285)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem)
    (limit : free u.mem ≤ (desc D H g a).firstFree+n*(G n L)) :
    let ok := (AuxRequest.facts down.original req high).1
    AuxLedger.Components ok P.length (u.pc+31) (callBits P W G n L)
      (chargeUnit P W G n L) := by
  intro ok
  let small := incoming P W G n L
  let table := tableBits P W G n L
  let full := callBits P W G n L
  let pay := chargeUnit P W G n L
  have bigger : small ≤ table ∧ table ≤ full := increasing P W G n L
  obtain ⟨words,init,code,step,host,_⟩ := initial h loc P G
  have atDesk : v.pc.size ≤ small := by rw [atSite];exact code
  obtain ⟨layer,cache⟩ := PopArrays.at_request h.spine down words init atDesk step req high limit
  have array : AuxScalar.ArrayBounds (AuxFields.popped D H g a i hi xs u) (u.pc+31) table :=
    AuxFields.widen layer (Nat.le_add_left ..)
  have sz : AuxScalar.Bounds ok (u.pc+31) full :=
    AuxFields.from_arrays down req high limit h.spine
      (words.trans bigger.1) (init.trans bigger.1) (atDesk.trans bigger.1) array
  have chart : AuxScalar.amount full ≤ pay := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have mid : switchUnit full ≤ pay := Nat.le_add_left ..
  have px : P.length.size ≤ full := host.trans (bigger.1.trans bigger.2)
  exact ⟨cache.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),sz.fields,
    (AuxScalar.chart sz).trans chart,(AuxScalar.publish sz).trans chart,
    (switch_aux sz px).trans (Nat.mul_le_mul_left _ mid),
    (AuxScalar.selector sz).trans (Nat.mul_le_mul_left _ chart)⟩

theorem all_components (h : Instance j c D L) (loc : Location D H g a pc (W n L))
    (start : s.pc = pc) (P : Program) (unit : ℕ) :
    let G := extra c j
    AuxLedger.Inputs D H g a unit (G n L) P s (callBits P W G n L) (chargeUnit P W G n L) := by
  intro G
  apply AuxLedger.inputs_of_local
  intro v atDesk down i hi xs u req high limit
  have paid := components (G:=G) h loc down (atDesk.trans (congrArg (·+285) start)) req high limit
  refine ⟨_,_,le_rfl,le_rfl,paid,?_⟩
  have room := FixedGrowth.allocation down h.spine req high
  have hd : column j c n = D.d := h.split_eq.symm
  unfold G extra
  rw [hd]
  exact room

theorem backward (c : Schedule) (j : Mode) (P : Program) (W : Cost) :
    Backward c j P W (extra c j) (reverseCost c j P W (extra c j)) := by
  intro m n D L H g a pc h loc s atSite _
  let G := extra c j
  let b := callBits P W G n L
  let U := chargeUnit P W G n L
  let unit := reverseCost c j P W G n L
  obtain ⟨_,_,_,inc,_,den⟩ := initial h loc P G
  have big := (increasing P W G n L).1.trans (increasing P W G n L).2
  have bound : AuxLedger.fee n D.d b U ≤ unit := by
    change _ ≤ AuxLedger.fee n (column j c n) b U
    rw [show column j c n = D.d from h.split_eq.symm]
  exact AuxLedger.list_budget h.spine.allowed (den.trans big) (inc.trans big)
    bound (all_components h loc atSite P unit)

theorem reverse_rates : ReverseRates := by
  intro c ρ δ fit j
  have hg := extra_rate fit j
  exact ⟨_,hg,fun P W hw => ⟨_,reverse_rate fit j P hw hg,backward c j P W⟩⟩

#print axioms initial
#print axioms components
#print axioms all_components
#print axioms backward
#print axioms reverse_rates
end CVPRelease.ListPrices
