import ExactCVP.ReleaseNativeRun

/-! # Uniform costs and conversion of a terminal probability to the public trial -/
namespace CVPRelease.Native
open LinftySVP.Algorithm (Program execute)
open CVP.Parameters (Schedule Cost HasRate Fits withSpace alpha expTwo expTwo_le)
open Spec (Basis Coeff cvpBits answer Stores Nearest)
open LargeGate (Main arms link envelope)
open GDD.Prob (eventProb outerMeasure_ne_top)
open scoped ENNReal

variable {big : Main} {c : Schedule} {H S Z : Program} {U hi F : Cost} {T : ℕ → ℕ}
    {m n B : ℕ} {A : Basis m n} {t : Fin m → ℚ} {ρ δ r : ℝ}

theorem rate (big : Main) (S Z : Program) (fit : Fits c ρ δ) (hr : 0 ≤ r)
    (hu : HasRate U r) (hh : HasRate hi r) (hf : HasRate F 0) :
    HasRate (withSpace (work big c S Z U hi F)) r := by
  have cap : HasRate (envelope c F) 0 := HasRate.add (SmallPrice.space_rate fit) hf
  have low : HasRate (LargeGate.fee c S) 0 := SmallPrice.rate fit _
  have call := SearchFork.rate (r:=arms big) (c:=c) (S:=S) (Z:=Z)
    (pc:=GreedyGate.next S) hr (low.raise hr) hh cap
  have push := ReturnGate.rates cap (pushPC big c S Z)
  have last := ExitFields.rate push.2 (writePC big c S Z)
  exact (((GreedyMachine.fee_rate c S hr hu).add (call.add (push.1.raise hr))).add
    (last.raise hr)).space hr

theorem polynomial (fit : Fits c ρ δ) (hr : 0 ≤ r) (h : HasRate U r) :
    ∃ C d : ℕ, ∀ n L : ℕ, Regime.main c n = false → U n L ≤ C*(L+1)^d := by
  obtain ⟨N,base⟩ := Filter.eventually_atTop.mp (Regime.eventually_main fit)
  obtain ⟨d,unit⟩ := h
  obtain ⟨K,_,all⟩ := unit 1 zero_lt_one
  obtain ⟨C,hC⟩ := exists_nat_gt (K * expTwo ((r+1)*N))
  refine ⟨C,d,?_⟩
  intro n L guard
  have small : n ≤ N := le_of_not_ge fun bad => by
    have := base n bad
    rw [guard] at this
    contradiction
  have size := expTwo_le (mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ N by exact_mod_cast small) (by positivity : 0 ≤ r+1))
  have le := (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg K)).trans hC.le
  exact_mod_cast (all n L).trans (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ((L:ℝ)+1)^d))

def event (A : Basis m n) (t : Fin m → ℚ) (s : LinftySVP.Algorithm.State) :=
  ∃ z, Stores s.mem (answer z) ∧ Nearest A t z

theorem Observed.success {law : PMF (Coeff n)} (obs : Observed H A t B law) :
    eventProb (execute H (cvpBits A t) (B+1)) {s | event A t s} =
      eventProb law {z | Nearest A t z} := by
  rw [← obs.mass]
  congr 1
  ext s; simp only [event,Set.mem_ofPred_eq,and_comm]

theorem Observed.trial {law : PMF (Coeff n)} (obs : Observed H A t B law)
    (h : 2/3 ≤ eventProb law {z | Nearest A t z}) :
    Spec.Trial H (cvpBits A t) B (Spec.CVPOutput n)
      (fun u => ∃ z, Stores u (answer z) ∧ Nearest A t z) := by
  constructor
  · intro y hy
    obtain ⟨halt,time,peak,out⟩ := obs.all y hy
    exact ⟨halt,time,peak,Or.inr out⟩
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (outerMeasure_ne_top _ _)]
    rw [← obs.success] at h
    simpa only [eventProb,event,ENNReal.toReal_div,ENNReal.toReal_ofNat] using h

/-- The universal full-rank endpoint also exposes the entire terminal law.
It is still conditional on the physical large search. -/
theorem complete (h : LargeGate.Pending big) (fit : Fits c ρ δ)
    (hs : Spec.ExactSVP S ρ) (hz : Spec.Triangle Z δ) :
    ∃ C : Cost, ∃ T, HasRate C (1-alpha c) ∧ Signed.Calls Z T ∧
      ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
        let b := C n (cvpBits A t).length
        Observed (link big c S Z) A t b (Driver.law c S Z (Rect.cost hs) T A t) ∧
        455/512 ≤ eventProb (execute (link big c S Z) (cvpBits A t) (b+1)) {s | event A t s} ∧
        Spec.Trial (link big c S Z) (cvpBits A t) b (Spec.CVPOutput n)
          (fun u => ∃ z, Stores u (answer z) ∧ Nearest A t z) := by
  obtain ⟨T,K,pos,hzwt,calls⟩ := Signed.calls_of_triangle Z hz
  obtain ⟨hi,F,hh,hf,arm⟩ := h fit hs hz T K pos hzwt calls
  have margin : ρ ≤ 1-alpha c := by
    linarith only [fit.preprocessing,fit.gamma_bounds.1,fit.margins.order.1,fit.margins.order.2]
  have hr := sub_nonneg.mpr fit.alpha_lt_one.le
  refine ⟨_,T,rate big S Z fit hr ((Rect.cost_rate hs).raise margin) hh hf,calls,?_⟩
  intro m n A t full b
  have out := physical full t fit.qmin hs (fun _ => arm)
  have success := Driver.success A t fit hs calls full
  exact ⟨out,success.trans_eq out.success.symm,
    out.trial ((by norm_num : (2:ℝ)/3 ≤ 455/512).trans success)⟩

#print axioms rate
#print axioms polynomial
#print axioms Observed.trial
#print axioms complete
end CVPRelease.Native
