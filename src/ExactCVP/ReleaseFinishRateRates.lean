import ExactCVP.ReleaseFinishRateInputs

/-! # Rate of the unit and of the charged return -/
namespace CVPRelease.FinishRate

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate scale_rate mul_zero_rate succ_rate addressBits_rate)

variable {X Y M N R K C : Cost} {ρ κ γ : ℝ}

theorem size_rate (h : HasRate X ρ) : HasRate (fun n L => (X n L).size) 0 :=
  addressBits_rate h

theorem max_rate (h : HasRate X 0) (k : HasRate Y 0) :
    HasRate (fun n L => max (X n L) (Y n L)) 0 :=
  (h.add k).mono fun _ _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem word_rate (h : HasRate X 0) : HasRate (fun n L => word (X n L)) 0 := by
  have ha := (scale_rate 50 h).add (const_rate 80)
  have hc := h.add ((const_rate 1).add (mul_zero_rate h
    (h.add ((const_rate 1).add (mul_zero_rate h h)))))
  exact (scale_rate 16 (ha.add (const_rate 1))).add (scale_rate 3
    ((hc.add (h.add ha)).add (const_rate 2)))

theorem stepPrice_rate (h : HasRate X 0) :
    HasRate (fun n L => stepPrice (X n L)) 0 := by
  have hw := word_rate h
  have hs := hw.add (const_rate 1)
  exact ((const_rate 28).add (scale_rate 3 hw)).add (mul_zero_rate hs hs)

/-- Uniform in rank and wire length, with one polynomial degree for
all choices of slack in HasRate. -/
theorem unit_rate (h : HasRate X 0) : HasRate (fun n L => unit (X n L)) 0 := by
  have copy := (const_rate 45).add (scale_rate 8 (((mul_zero_rate h h).add h).add h))
  have pass := ((scale_rate 35 h).add
    (mul_zero_rate h ((scale_rate 9 h).add (const_rate 16)))).add (const_rate 182)
  have clean := ((const_rate 228).add (scale_rate 52 h)).add
    (mul_zero_rate h ((scale_rate 10 h).add (const_rate 17)))
  exact mul_zero_rate (((copy.add (const_rate 2)).add pass).add clean) (stepPrice_rate h)

/-- Each parameter can vary independently. r, k, f and the other
address and scalar arguments are lengths, including the length of cap. -/
theorem polynomial_rate {g u v r k mat tgt roots moves f pc cap a d b q : Cost}
    (hm : HasRate M 0) (hn : HasRate N 0) (hg : HasRate g 0)
    (hu : HasRate u 0) (hv : HasRate v 0) (hr : HasRate r 0) (hk : HasRate k 0)
    (hmx : HasRate mat 0) (ht : HasRate tgt 0) (hro : HasRate roots 0) (hmv : HasRate moves 0)
    (hf : HasRate f 0) (hp : HasRate pc 0) (hc : HasRate cap 0)
    (ha : HasRate a 0) (hd : HasRate d 0) (hb : HasRate b 0) (hq : HasRate q 0) :
    HasRate (fun n L => polynomial (M n L) (N n L) (g n L) (u n L) (v n L)
      (r n L) (k n L) (mat n L) (tgt n L) (roots n L) (moves n L) (f n L)
      (pc n L) (cap n L) (a n L) (d n L) (b n L) (q n L)) 0 := by
  have data := ((((((hm.add hn).add hg).add hu).add hv).add hr).add hk)
  have ptr := (((((data.add hmx).add ht).add hro).add hmv).add hf).add hp
  exact unit_rate (((((ptr.add hc).add ha).add hd).add hb).add hq)

theorem count_rate (hr : HasRate R ρ) (hk : HasRate K κ) (hc : HasRate C γ)
    (r : 0 ≤ ρ) (k : 0 ≤ κ) (c : 0 ≤ γ) :
    HasRate (fun n L => count (R n L) (K n L) (C n L)) (ρ+κ+γ) :=
  ((succ_rate r hr).mul (succ_rate k hk)).mul (succ_rate c hc)

theorem budget_rate (hr : HasRate R ρ) (hk : HasRate K κ) (hc : HasRate C γ)
    (r : 0 ≤ ρ) (k : 0 ≤ κ) (c : 0 ≤ γ) (hx : HasRate X 0) :
    HasRate (fun n L => budget (R n L) (K n L) (C n L) (X n L)) (ρ+κ+γ) :=
  mul_zero_rate (count_rate hr hk hc r k c) (unit_rate hx)

theorem cellBits_rate (hm : HasRate M 0) (hn : HasRate N 0)
    (hr : HasRate R 0) (hk : HasRate K 0) :
    HasRate (fun n L => cellBits (M n L) (N n L) (R n L) (K n L)) 0 :=
  ((((scale_rate 3 hm).add (scale_rate 8 hn)).add (scale_rate 2 hr)).add
    (scale_rate 3 hk)).add (const_rate 29)

/-- The incoming sparse base can itself be too large for *any*
exponential rate. Only its width is used. -/
theorem endAt_rate {F : ℕ → ℕ → Call}
    (hm : HasRate (fun n L => (F n L).m) 0)
    (hn : HasRate (fun n L => (F n L).n) 0)
    (hr : HasRate (fun n L => (F n L).R.size) 0)
    (hk : HasRate (fun n L => (F n L).K.size) 0)
    (hf : HasRate (fun n L => (F n L).p.free.size) 0) :
    HasRate (fun n L => (F n L).endAt.size) 0 :=
  (succ_rate le_rfl (max_rate hf (cellBits_rate hm hn hr hk))).mono fun _ _ => Call.end_size _

/-- Conditions outside the three numerical multiplicities. At an actual
entry all four input pointers are bounded by the incoming free pointer. -/
structure Parameters (F : ℕ → ℕ → Call) : Prop where
  rows : HasRate (fun n L => (F n L).m) 0
  cols : HasRate (fun n L => (F n L).n) 0
  wire : HasRate (fun n L => (Spec.cvpBits (F n L).A (F n L).t).length) 0
  roots : HasRate (fun n L => rowWidth (F n L).raw) 0
  moves : HasRate (fun n L => rowWidth (F n L).us) 0
  free : HasRate (fun n L => (F n L).p.free.size) 0
  pc : HasRate (fun n L => (F n L).pc.size) 0
  a : HasRate (fun n L => (F n L).a.size) 0
  d : HasRate (fun n L => (F n L).d.size) 0
  b : HasRate (fun n L => (F n L).b.natAbs.size) 0
  q : HasRate (fun n L => (F n L).q.natAbs.size) 0

/-- The measured physical price itself has only the three numerical
rates. No premise about setup, computed addresses or any survivor is needed. -/
theorem price_rate {F : ℕ → ℕ → Call} (h : Parameters F)
    (hr : HasRate (fun n L => (F n L).R) ρ) (hk : HasRate (fun n L => (F n L).K) κ)
    (hc : HasRate (fun n L => (F n L).p.cap) γ) (r : 0 ≤ ρ) (k : 0 ≤ κ) (c : 0 ≤ γ) :
    HasRate (fun n L => (F n L).price) (ρ+κ+γ) := by
  have data := (((h.rows.add h.cols).add h.wire).add h.roots).add h.moves
  have lists := ((data.add (size_rate hr)).add (size_rate hk)).add (size_rate hc)
  have widths := (((((lists.add h.free).add h.pc).add h.a).add h.d).add h.b).add h.q
  apply (budget_rate hr hk hc r k c widths).mono
  intro n L
  apply Small.price
  constructor
  all_goals simp only [Call.R, Call.K, inputWidth_eq]
  all_goals omega

#print axioms unit_rate
#print axioms polynomial_rate
#print axioms budget_rate
#print axioms endAt_rate
#print axioms price_rate

end CVPRelease.FinishRate
