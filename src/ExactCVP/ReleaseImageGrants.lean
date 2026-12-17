import ExactCVP.ReleaseImageActive
import ExactCVP.ReleaseHeaderFee
import ExactCVP.ReleaseHotPriceBounds
import ExactCVP.ReleaseRoundArena

/-! # Price both ordered list calls using an address-independent list grant -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open HotSetup (finish)
open HotPair (allowance)
open RoundStart (baseWidth)
open LinkRate (const_rate)

structure Grants where
  direct : Cost
  hot : Cost
  digits : Cost

def Grants.arena (a : Grants) : RoundArena.Plan := ⟨a.direct,a.hot,OrientRate.dataWidth⟩

def Grants.plan (a : Grants) (c : Schedule) : Plan :=
  ⟨(fun n L => baseWidth n L + a.digits n L + (OrientRate.dataWidth n L+3)),
    a.arena.direct,a.arena.paired c⟩

structure Bounded (a : Grants) : Prop where
  direct : RoundArena.Small a.direct
  hot : RoundArena.Small a.hot
  digits : HasRate a.digits 0

variable {a : Grants} {c : Schedule} {ρ δ : ℝ} {D H U : Cost} {S Z : Program}
    {m n K L F : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {z s v : State} {T : ℕ → ℕ}

theorem Bounded.valid (h : Bounded a) (fit : Fits c ρ δ) : Valid (a.plan c) := by
  have arena : RoundArena.Rates a.arena := ⟨h.direct,h.hot,OrientRate.dataWidth_rate⟩
  exact ⟨(RoundStart.baseWidth_rate.add h.digits).add
    (OrientRate.dataWidth_rate.add (const_rate 3)),arena.direct,arena.paired fit,
    fun n L => (Nat.le_add_right ..).trans (Nat.le_add_right ..)⟩

theorem room (a : Grants) (c : Schedule) (hm : m ≤ L) (F : ℕ) :
    let A := finish (F+38) m n
    let H := allowance A (a.hot n L)
    let last := F + (a.plan c).hotCells n L
    H + 1 + OrientRate.G c OrientRate.dataWidth n L ≤ last ∧ A ≤ last ∧ F+38 ≤ last := by
  intro A H last
  have bound := RoundArena.setup_le (n:=n) hm
  have eq : A = F+38+RoundArena.setup n m := RoundArena.cursor_eq ..
  have top : last = F + (38+RoundArena.setup n L+18+a.hot n L+8+a.hot n L+4+
      OrientRate.G c OrientRate.dataWidth n L) := rfl
  unfold H allowance
  omega

def pairedCost (a : Grants) (c : Schedule) (S Z : Program) (K : ℕ) (list : Cost) : Cost :=
  let W := activeBits (a.plan c) c S Z
  fun n L => HotPrice.fee W W n L + (list n L + list n L + HeaderFee.Over (W n L) +
    HotPair.searchCost c Z K OrientRate.dataWidth W n L)

theorem paired_rate (valid : Bounded a) (fit : Fits c ρ δ) (S Z : Program) (K : ℕ)
    (time : HasRate H (1-gamma c)) : HasRate (pairedCost a c S Z K H) (1-gamma c) := by
  have hw := active_rate (valid.valid fit) fit S Z
  have pos : 0 ≤ 1-gamma c := by linarith only [fit.gamma_bounds.2]
  exact ((HotPrice.fee_rate hw hw).raise pos).add
    (((time.add time).add ((HeaderFee.Over_rate hw).raise pos)).add
      (HotPair.search_rate fit OrientRate.dataWidth_rate hw Z K))

def atPair (c : Schedule) (Z : Program) (z : State) := RoundStack.pairedPC (slots c Z) z.pc

theorem atPair_le (c : Schedule) (Z : Program) (loc : z.pc = RoundStart.start S) :
    atPair c Z z + 820 + 20979 + 18 ≤ (compile c S Z).length := by
  have direct : RoundStack.directLength (slots c Z) z.pc = 10542 := ListInvoke.direct_length _
  rw [atPair,RoundStack.paired_eq,direct,loc,(RoundStart.start_eq S).2,length]
  omega

#print axioms Bounded.valid
#print axioms room
#print axioms paired_rate
#print axioms atPair_le
end CVPRelease.ReleaseImage
