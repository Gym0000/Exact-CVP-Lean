import ExactCVP.ReleaseImageLists
import ExactCVP.ReleaseListData

/-! # Arithmetic certificates for the two literal requests -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open ListData (Bounds WidthCases)
open ListHeaders (Side)
open RootReturn (Data)
open TapeRAM (Tape)
open InputBounds (W)

variable {c : Schedule} {S Z : Program} {U : Cost} {m n w : ℕ}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {u q : Grid.Width}

theorem cold_data (h : ColdConsumer.Live c A t x us q w) (fields matrix target moves : ℕ) :
    Bounds c (ColdConsumer.request c A t x us q fields matrix target moves)
      (cvpBits A t).length := by
  let D := ColdConsumer.request c A t x us q fields matrix target moves
  let L := (cvpBits A t).length
  have main := Regime.runs_iff.mpr h.regime
  have wc : WidthCases c D := .inl ⟨rfl,rfl,h.pair,rfl,rfl⟩
  have pair := ListData.pair_bounds h.inputs h.pair
  obtain ⟨dp,dn,ap,an⟩ := wc.depths main
  obtain ⟨len,_,_,le,_⟩ := h.movement
  have eq : (D.x:ℚ)/D.y = GridSolve.decode q := (GridSolve.decode_eq q).symm
  have zero : (D.b:ℚ)/D.q = RationalChart.Exact.zero := by
    change ((0:ℤ):ℚ)/(1:ℤ) = _
    rw [Int.cast_zero,zero_div,RationalChart.Exact.zero_eq]
  have cert : SpineBudget.Original D.A D.t ((D.x:ℚ)/D.y) ((D.b:ℚ)/D.q) D.d D.a L
      (SpineBudget.backwards D.A ((D.x:ℚ)/D.y)) := by
    rw [eq,zero]
    exact h.original
  have dims := h.inputs.original
  have input := cert.input
  have pos : (D.x:ℚ)/D.y ∈ GridSolve.positions D.A D.d := pair.position
  have dim : n ≤ m := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using input.independent.fintype_card_le_finrank
  change Bounds c D L
  exact ⟨⟨len,le,h.rows⟩,main,dims.rows,dims.cols,dims.entries,h.rank,dim,input.independent,wc,
    ⟨dp,dn⟩,⟨ap,an⟩,h.split,pair.positive,le_refl 0,one_pos,pair.numer,pair.denom,
    Nat.zero_le _,by change (1:ℕ).size ≤ W L; rw [show (1:ℕ).size=1 by decide]; exact InputBounds.W_pos L,input.scale.positive,input.scale.fits,
    input.marginNonneg,input.marginFits,input.target.length,pos,(List.mem_filter.mp pos).2,
    cert,fun _ => ListData.raw_bounds cert⟩

theorem hot_data (main : Regime.main c n = true) (full : LinearIndependent ℚ A.col)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hs : us ∈ (ForestInput.moving (current A x) RecPlan.fair (NetCall.service S U) c 4).support)
    (hu : u ∈ TrialTable.coldPairs (current A x) c)
    (hq : q ∈ TrialTable.hotPairs (current A x) c) (tag : Tape n) (p f : ℕ) (side : Side) :
    Bounds c (WarmConsumer.request c A t x us u q tag p f side) (cvpBits A t).length := by
  have moved : us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S U) c 4).support :=
    Eq.mp (congrArg (fun B : Basis m n =>
      us ∈ (ForestInput.moving B RecPlan.fair (NetCall.service S U) c 4).support)
      (show current A x = (replay A x n).basis from rfl)) hs
  refine ListData.hot main full hx moved hu hq tag rfl ?_ rfl rfl rfl rfl rfl rfl rfl
  cases side
  · exact .inl rfl
  · exact .inr rfl

#print axioms cold_data
#print axioms hot_data
end CVPRelease.ReleaseImage
