import ExactCVP.ReleaseImagePlan

/-! # Charge the two real 119-step caller blocks to every corresponding visit -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open Spec (Basis Coeff cvpBits)
open RoundStart (core capacity baseWidth)
open Greedy (Tapes)
open RoundImage (Core)

variable {p : Plan} {c : Schedule} {ρ δ : ℝ} {D H : Cost} {S Z : Program}
  {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
  {us : List (Coeff n)} {z : State} {T : ℕ → ℕ}

noncomputable def actual (p : Plan) (c : Schedule) (A : Basis m n)
    (t : Fin m → ℚ) (x : Tapes n) (z : State) (Z : Program) (T : ℕ → ℕ) :=
  let L := (cvpBits A t).length
  let g := p.growth n L
  core c A t x z Z T (p.width n L) (capacity z.mem g) g

namespace Source
variable (h : Source c A t x us z)
include h

theorem reserved (p : Plan) (Z : Program) (T : ℕ → ℕ) :
    RoundRate.reserve (actual p c A t x z Z T) = actual p c A t x z Z T := by
  let r := actual p c A t x z Z T
  have data : TurnTable.read z.mem = r.script := h.ready.resident.read_eq
  have eq : r.floor+r.charge r.script = r.top := by
    change _ = capacity z.mem r.growth
    rw [capacity,data];rfl
  change {r with top := r.floor + r.charge r.script} = r
  rw [eq]

theorem counts (p : Plan) (Z : Program) (T : ℕ → ℕ) :
    RoundRate.Counts c (actual p c A t x z Z T) (cvpBits A t).length :=
  RoundRate.Accepted.replay_counts ⟨rfl,rfl,rfl⟩ h.stock.full t

theorem sized (p : Plan) (Z : Program) (T : ℕ → ℕ) (D H : Cost) :
    RoundRate.Sized (p.limits c D H) (actual p c A t x z Z T) (cvpBits A t).length :=
  ⟨le_rfl,h.ready.bound,le_rfl,le_rfl,Setup.size_self n⟩

theorem limit (p : Plan) (Z : Program) (T : ℕ → ℕ) :
    (actual p c A t x z Z T).top.size ≤ p.cap c n (cvpBits A t).length := by
  have le := RoundRate.top_le (h.counts p Z T) (h.sized p Z T (fun _ _ => 0) (fun _ _ => 0))
  rw [h.reserved] at le
  exact le

theorem push_price (p : Plan) (Z : Program) (T : ℕ → ℕ) (D : Cost) :
    let r := actual p c A t x z Z T
    let L := (cvpBits A t).length
    RoundStack.fee r (D n L) ≤ p.wrap c D n L := by
  intro r L
  have parent : bits (r.source 257) ≤ Plan.stored c n L := by
    change bits (z.mem 257) ≤ _
    rw [h.ready.root]
    exact Nat.zero_le _
  have sizes : ∀ i, RoundImage.fixed i → bits (r.source i) ≤ Plan.stored c n L := h.saved
  have top := h.limit p Z T
  have mBound := (Setup.size_self m).trans (InputBounds.input h.stock.full t).rows
  have nBound := Setup.size_self n
  have score : ScoreRAM.scoreWidth r.width m n ≤ 2*(2*p.width n L+n+1)+L := by
    change 2*(2*p.width n L+n.size+1)+m.size ≤ _
    gcongr
  have cap : r.top.size ≤ p.cap c n L := top
  have w : RoundStack.wordBound r (Plan.stored c n L) ≤ p.word c n L := by
    rw [RoundStack.wordBound,Plan.word]
    exact max_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      (max_le (cap.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
        (score.trans (Nat.le_add_left ..)))
  have paid : RoundStack.sideBound r (Plan.stored c n L) ≤ p.stack c n L := by
    unfold RoundStack.sideBound TurnStack.cost Plan.stack
    change (1+3*r.top.size + (RoundStack.wordBound r (Plan.stored c n L)+r.top.size+3)^2)*119 ≤ _
    gcongr
  exact (RoundStack.fee_le (r:=r) parent sizes (D n L)).trans
    (Nat.add_le_add paid (Nat.add_le_add_left paid _))

theorem charge (p : Plan) (Z : Program) (T : ℕ → ℕ) (D H : Cost)
    (loc : z.pc = RoundStart.start S) :
    let r := actual p c A t x z Z T
    let L := (cvpBits A t).length
    RoundStack.total r (slots c Z) z.pc (D n L) (H n L) ≤ (p.budget c S Z D H).bill n L := by
  intro r L
  have le := RoundRate.costAll_le (h.counts p Z T)
    (h.sized p Z T (p.wrap c D) (p.wrap c H)) (b:=family c S Z)
    (pc:=RoundStart.start S) (h.push_price p Z T D) (h.push_price p Z T H)
  rw [h.reserved] at le
  rw [loc]
  exact le

end Source

#print axioms Source.reserved
#print axioms Source.counts
#print axioms Source.sized
#print axioms Source.limit
#print axioms Source.push_price
#print axioms Source.charge
end CVPRelease.ReleaseImage
