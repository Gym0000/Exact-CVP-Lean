import ExactCVP.ReleaseRoundRateSpace

/-!
# Uniform prices of the fixed image and its mixed trial loop

The table contributes at most W direct calls and W times the copy
factor paired calls. The body prices multiply their own counts. Even
with both body prices set to zero, the loop still pays for initialization,
all dispatches, the direct skip, score updates, back edges and handoff.
-/
namespace CVPRelease.RoundRate

open CVP.Parameters (Schedule Cost HasRate Fits alpha beta gamma)
open RoundImage (Branches Core)
open LinkRate (const_rate scale_rate rank_rate length_rate mul_zero_rate)
open FinishRate (max_rate)
open InputBounds (W W_rate)

variable {c : Schedule} {ρ δ : ℝ} {p : Limits} {b : Branches} {pc m n L D H : ℕ}
    {r : Core m n}

section Unit
variable {A V M N : Cost}

theorem operand_rate (b : Branches) (pc : ℕ) (ha : HasRate A 0)
    (hv : HasRate V 0) (hn : HasRate N 0) :
    HasRate (fun n L => operandAt b pc (A n L) (V n L) (N n L)) 0 :=
  (((const_rate (pcBits b pc)).add (scale_rate 4 ha)).add (scale_rate 5 hv)).add (width_rate hn)

theorem square_rate (ha : HasRate A 0) : HasRate (fun n L => (A n L)^2) 0 := by
  simp only [pow_two]
  exact mul_zero_rate ha ha

theorem inspect_rate (b : Branches) (pc : ℕ) (ha : HasRate A 0)
    (hv : HasRate V 0) (hn : HasRate N 0) :
    HasRate (fun n L => inspectAt b pc (A n L) (V n L) (N n L)) 0 := by
  have u := operand_rate b pc ha hv hn
  have price := ((const_rate 1).add (scale_rate 3 (u.add (const_rate 10)))).add
    (square_rate (u.add (const_rate 13)))
  exact mul_zero_rate price (const_rate 21)

theorem branch_rate (target : ℕ) (ha : HasRate A 0) :
    HasRate (fun n L => branchAt target (A n L)) 0 :=
  (const_rate (9 + ShortBits.width target)).add ha

theorem directJump_rate (b : Branches) (pc : ℕ) (ha : HasRate A 0) :
    HasRate (fun n L => jumpAt b pc (A n L)) 0 :=
  branch_rate (RoundImage.score b pc) ha

theorem scoreFee_rate (b : Branches) (pc : ℕ) (ha : HasRate A 0) (hv : HasRate V 0)
    (hm : HasRate M 0) (hn : HasRate N 0) :
    HasRate (fun n L => scoreAt b pc (A n L) (V n L) (M n L) (N n L)) 0 := by
  have addr := max_rate ha (const_rate (ShortBits.width (RoundImage.donePC b pc)))
  have words := ((((scale_rate 4 hv).add (scale_rate 2 (width_rate hn))).add
    (width_rate hm)).add addr).add (const_rate 5)
  have tick := ((const_rate 1).add (scale_rate 3 addr)).add (square_rate (words.add (const_rate 1)))
  have steps := (mul_zero_rate hm ((scale_rate 10 hn).add (const_rate 17))).add (const_rate 30)
  exact (mul_zero_rate tick steps).add (branch_rate (RoundImage.head pc) ha)

theorem finishFee_rate (b : Branches) (pc : ℕ) (ha : HasRate A 0)
    (hv : HasRate V 0) (hn : HasRate N 0) :
    HasRate (fun n L => finishAt b pc (A n L) (V n L) (N n L)) 0 :=
  (inspect_rate b pc ha hv hn).add ((const_rate 54).add (scale_rate 4 ha))

end Unit

/-- Evaluate the very same four fees at the uniform bounds. The ambient
dimension is bounded by the original wire length. -/
def limitsAt (c : Schedule) (p : Limits) (b : Branches) (pc n L D H : ℕ) :=
  feesAt b pc (topBits c p n L) (p.width n L) L n D H

/-- Four independent rates for a single visit or the closing dispatch. -/
structure FeeRates (f : ℕ → ℕ → TrialFold.Fees) (u v : ℝ) : Prop where
  direct : HasRate (fun n L => (f n L).direct) u
  trial : HasRate (fun n L => (f n L).trial) v
  fallback : HasRate (fun n L => (f n L).fallback) 0
  done : HasRate (fun n L => (f n L).done) 0

theorem limitsAt_rates {D H : Cost} {u v : ℝ} (fit : Fits c ρ δ) (h : Rates c p)
    (b : Branches) (pc : ℕ) (hd : HasRate D u) (hh : HasRate H v) (du : 0 ≤ u) (hv : 0 ≤ v) :
    FeeRates (fun n L => limitsAt c p b pc n L (D n L) (H n L)) u v := by
  have a := topBits_rate fit h
  have i := inspect_rate b pc a h.width rank_rate
  have j := directJump_rate b pc a
  have s := scoreFee_rate b pc a h.width length_rate rank_rate
  exact ⟨(i.raise du).add ((hd.add (j.raise du)).add (s.raise du)),
    (i.raise hv).add (hh.add (s.raise hv)), i.add s, finishFee_rate b pc a h.width rank_rate⟩

theorem fees_rate (fit : Fits c ρ δ) (h : Rates c p) (b : Branches) (pc : ℕ) :
    FeeRates (fun n L => limitsAt c p b pc n L (p.direct n L) (p.trial n L))
      (1 - alpha c) (1 - gamma c) :=
  limitsAt_rates fit h b pc h.direct h.trial
    (by linarith only [fit.margins.order.1, fit.margins.order.2, fit.gamma_bounds.2])
    (by linarith only [fit.gamma_bounds.2])

def overhead (c : Schedule) (p : Limits) (b : Branches) (pc : ℕ) : Cost := fun n L =>
  total (limitsAt c p b pc n L 0 0) (W L) (trials c n L)

def price (c : Schedule) (p : Limits) (b : Branches) (pc : ℕ) : Cost := fun n L =>
  total (limitsAt c p b pc n L (p.direct n L) (p.trial n L)) (W L) (trials c n L)

theorem price_eq (c : Schedule) (p : Limits) (b : Branches) (pc n L : ℕ) :
    price c p b pc n L = overhead c p b pc n L +
      W L * p.direct n L + trials c n L * p.trial n L := by
  simp only [price, overhead, total, limitsAt, feesAt]
  ring

theorem overhead_rate (fit : Fits c ρ δ) (h : Rates c p) (b : Branches) (pc : ℕ) :
    HasRate (overhead c p b pc) (beta c) := by
  have f := limitsAt_rates fit h b pc (const_rate 0) (const_rate 0) le_rfl le_rfl
  have pos := (fit.margins.saving.trans fit.margins.order.1).le
  have direct := (mul_zero_rate W_rate f.direct).raise pos
  have hot := mul_zero_rate (trials_rate fit) f.trial
  exact ((const_rate 27).raise pos).add
    ((direct.add ((f.fallback.raise pos).add hot)).add (f.done.raise pos))

theorem direct_rate (h : Rates c p) :
    HasRate (fun n L => W L * p.direct n L) (1 - alpha c) := by
  have u := W_rate.mul h.direct
  rw [zero_add] at u
  exact u

theorem paired_rate (fit : Fits c ρ δ) (h : Rates c p) :
    HasRate (fun n L => trials c n L * p.trial n L) (beta c + (1 - gamma c)) :=
  (trials_rate fit).mul h.trial

theorem price_rate (fit : Fits c ρ δ) (h : Rates c p) (b : Branches) (pc : ℕ) :
    HasRate (price c p b pc) (1 - alpha c) := by
  have ctl := (overhead_rate fit h b pc).raise (show beta c ≤ 1 - alpha c by
    linarith only [fit.margins.trials, fit.gamma_bounds.2])
  have hot := (paired_rate fit h).raise (show beta c + (1 - gamma c) ≤ 1 - alpha c by
    linarith only [fit.margins.trials])
  exact ((ctl.add (direct_rate h)).add hot).mono fun n L => (price_eq c p b pc n L).le

/-- All inequalities here are about the actual placed overhead at the
exact reservation. They do not require a program execution. -/
structure Prices (c : Schedule) (p : Limits) (r : Core m n) (b : Branches)
    (pc L D H : ℕ) : Prop where
  top : (reserve r).top.size ≤ topBits c p n L
  inspect : RoundImage.inspect (reserve r) b pc ≤ inspectAt b pc (topBits c p n L) (p.width n L) n
  jump : RoundImage.directJump (reserve r) b pc ≤ jumpAt b pc (topBits c p n L)
  score : RoundImage.scoreFee (reserve r) b pc ≤
    scoreAt b pc (topBits c p n L) (p.width n L) L n
  finish : RoundImage.finishFee (reserve r) b pc ≤
    finishAt b pc (topBits c p n L) (p.width n L) n
  fees : Below (RoundImage.fees (reserve r) b pc D H)
    (limitsAt c p b pc n L (p.direct n L) (p.trial n L))
  control : RoundImage.costAll (reserve r) b pc 0 0 ≤ overhead c p b pc n L
  time : RoundImage.costAll (reserve r) b pc D H ≤ price c p b pc n L

theorem prices (counts : Counts c r L) (s : Sized p r L) (b : Branches) (pc : ℕ)
    (hd : D ≤ p.direct n L) (hh : H ≤ p.trial n L) : Prices c p r b pc L D H := by
  have a := top_le counts s
  have paid := fees_mono (b := b) (pc := pc) a s.width counts.rows (le_refl n) hd hh
  have ctl := fees_mono (b := b) (pc := pc) a s.width counts.rows (le_refl n)
    (le_refl 0) (le_refl 0)
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inspect_eq]
    exact inspect_mono a s.width le_rfl
  · rw [directJump_eq]
    exact directJump_mono a
  · rw [scoreFee_eq]
    exact scoreFee_mono a s.width counts.rows le_rfl
  · rw [finishFee_eq]
    exact finishFee_mono a s.width le_rfl
  · rw [fees_eq]
    exact paid
  · rw [costAll_eq]
    exact total_mono ctl counts.left counts.paired_le
  · rw [costAll_eq]
    exact total_mono paid counts.left counts.paired_le

theorem costAll_le (counts : Counts c r L) (s : Sized p r L)
    (hd : D ≤ p.direct n L) (hh : H ≤ p.trial n L) :
    RoundImage.costAll (reserve r) b pc D H ≤ price c p b pc n L :=
  (prices counts s b pc hd hh).time

/-- One set of functions works for all actual data sharing the same
public rank and wire length. -/
theorem uniform (fit : Fits c ρ δ) (h : Rates c p) (b : Branches) (pc : ℕ) :
    (RoundImage.program b pc).length = 103 + (b.direct (RoundImage.cold pc)).length +
      (b.paired (RoundImage.hot b pc)).length ∧
    HasRate (topBits c p) 0 ∧ HasRate (overhead c p b pc) (beta c) ∧
    HasRate (price c p b pc) (1 - alpha c) ∧
    ∀ {m n L D H} {r : Core m n}, Counts c r L → Sized p r L →
      D ≤ p.direct n L → H ≤ p.trial n L → Prices c p r b pc L D H :=
  ⟨RoundImage.length b pc, topBits_rate fit h, overhead_rate fit h b pc, price_rate fit h b pc,
    fun count size hd hh => prices count size b pc hd hh⟩

end CVPRelease.RoundRate
