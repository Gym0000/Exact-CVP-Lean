import ExactCVP.ReleaseEstimates
import ExactCVP.ReleaseRoundRate

/-! # Choose the address allowance before paying for any of the trials -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open Spec (Basis Coeff cvpBits)
open RoundStart (core capacity baseWidth)
open Greedy (Tapes)
open TrialStock (atReg)
open LinkRate (const_rate scale_rate rank_rate length_rate mul_zero_rate)

structure Plan where
  width : Cost
  coldCells : Cost
  hotCells : Cost

structure Valid (p : Plan) : Prop where
  width : HasRate p.width 0
  cold : HasRate (fun n L => (p.coldCells n L).size) 0
  hot : HasRate (fun n L => (p.hotCells n L).size) 0
  scorer : ∀ n L, baseWidth n L ≤ p.width n L

namespace Plan
variable (p : Plan)

def growth (n L : ℕ) : TrialFold.Fees := ⟨p.coldCells n L,p.hotCells n L,n,0⟩
def limits (c : Schedule) (D H : Cost) : RoundRate.Limits :=
  ⟨D,H,p.width,RoundStart.pointers c,fun n L => (p.coldCells n L).size,
    fun n L => (p.hotCells n L).size,fun n _ => n⟩

def cap (c : Schedule) := RoundRate.topBits c (p.limits c (fun _ _ => 0) (fun _ _ => 0))

def stored (c : Schedule) : Cost := fun n L => TrialStock.width n L + RoundStart.pointers c n L

def word (c : Schedule) : Cost := fun n L =>
  stored c n L + p.cap c n L + (2*(2*p.width n L+n+1)+L)

def stack (c : Schedule) : Cost := fun n L =>
  (1+3*p.cap c n L + (p.word c n L + p.cap c n L + 3)^2)*119

def wrap (c : Schedule) (D : Cost) : Cost := fun n L =>
  p.stack c n L + (D n L + p.stack c n L)

def budget (c : Schedule) (S Z : Program) (D H : Cost) : Prices :=
  ⟨p.width,D,H,p.coldCells,p.hotCells,
    RoundRate.price c (p.limits c (p.wrap c D) (p.wrap c H)) (family c S Z)
      (RoundStart.start S),p.cap c⟩

end Plan

variable {p : Plan} {c : Schedule} {ρ δ : ℝ} {D H : Cost} {S Z : Program}

namespace Valid
variable (hp : Valid p) (fit : Fits c ρ δ)
include hp fit

theorem limits (hd : HasRate D (1-alpha c)) (hh : HasRate H (1-gamma c)) :
    RoundRate.Rates c (p.limits c D H) :=
  ⟨hd,hh,hp.width,RoundStart.pointers_rate fit,hp.cold,hp.hot,rank_rate⟩

theorem cap : HasRate (p.cap c) 0 := by
  have zero : HasRate (fun _ _ => 0) 0 := const_rate 0
  exact RoundRate.topBits_rate fit (hp.limits fit
    (zero.raise (sub_nonneg.mpr fit.alpha_lt_one.le))
    (zero.raise (by linarith only [fit.gamma_bounds.2])))

theorem word : HasRate (p.word c) 0 :=
  (((TrialStock.width_rate.add (RoundStart.pointers_rate fit)).add (hp.cap fit)).add
    ((scale_rate 2 (((scale_rate 2 hp.width).add rank_rate).add (const_rate 1))).add length_rate))

theorem stack : HasRate (p.stack c) 0 := by
  have head := (const_rate 1).add (scale_rate 3 (hp.cap fit))
  have cost := SvcRate.pow_rate (((hp.word fit).add (hp.cap fit)).add (const_rate 3)) 2
  exact mul_zero_rate (head.add cost) (const_rate 119)

theorem wrap {r : ℝ} (hr : 0 ≤ r) (h : HasRate D r) : HasRate (p.wrap c D) r :=
  let hs := (hp.stack fit).raise hr
  hs.add (h.add hs)

theorem budget (S Z : Program) (hd : HasRate D (1-alpha c)) (hh : HasRate H (1-gamma c)) :
    HasRate (p.budget c S Z D H).bill (1-alpha c) ∧
    HasRate (p.budget c S Z D H).bound 0 :=
  ⟨RoundRate.price_rate fit (hp.limits fit
    (hp.wrap fit (sub_nonneg.mpr fit.alpha_lt_one.le) hd)
    (hp.wrap fit (by linarith only [fit.gamma_bounds.2]) hh)) _ _,hp.cap fit⟩

end Valid

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {z : State} {T : ℕ → ℕ}

namespace Source
variable (h : Source c A t x us z)
include h

theorem saved (i : ℕ) (live : RoundImage.fixed i) :
    bits (z.mem i) ≤ Plan.stored c n (cvpBits A t).length := by
  have lr : TrialStock.Live i ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 226 ∨ i = 227 := by
    unfold TrialStock.Live
    unfold RoundImage.fixed at live
    omega
  obtain ⟨s,_,_,_,_,_,out,_⟩ := h.ready.previous
  have old (j : ℕ) (valid : TrialStock.Live j) : bits (z.mem j) ≤ Plan.stored c n (cvpBits A t).length :=
    (h.stock.port j valid).trans (Nat.le_add_right ..)
  have toOld (k : ℕ) (reg : TrialStock.Live k) (eq : z.mem i = s.mem k) :
      bits (z.mem i) ≤ Plan.stored c n (cvpBits A t).length := by
    have same : z.mem k = s.mem k := out.low k
      (by unfold ColdCache.held;unfold TrialStock.Live at reg;omega)
      (by unfold TrialStock.Live at reg;omega)
    rw [eq,← same];exact old k reg
  rcases lr with a|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old i a
  · exact toOld _ (by decide) out.bank.1
  · exact toOld _ (by decide) out.bank.2.1
  · exact toOld _ (by decide) out.bank.2.2.1
  · exact toOld _ (by decide) out.bank.2.2.2
  · rw [h.cols]
    exact h.ready.fresh_sizes.1.trans (Nat.le_add_left ..)
  · rw [h.addr]
    exact h.ready.fresh_sizes.2.1.trans (Nat.le_add_left ..)

end Source
#print axioms Valid.budget
#print axioms Valid.cap
#print axioms Source.saved
end CVPRelease.ReleaseImage
