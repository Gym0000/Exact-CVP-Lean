import ExactCVP.ReleaseRegimeCode
import ExactCVP.ReleaseNext
import ExactCVP.ReleaseAccuracyFinite
import ExactCVP.ReleaseTiny

/-!
# A rank test without any asymptotic threshold as program data

The physical dispatcher only needs the rank and the two fixed integers.
Failure of a local test goes to bounded-rank enumeration. Eventual estimates
are used to bound its rank-dependent cost, never to compute this branch.
-/
namespace CVPRelease.Regime
open CVP.Parameters Filter

theorem logarithm_eq (n : ℕ) : logarithm n = ell n := by
  rw [logarithm,ell,ScalarBounds.clog_two_eq_size,ScalarBounds.bits_eq_size]

theorem pad_eq (n : ℕ) : pad n = padding n := by rw [pad,padding,logarithm_eq]

theorem height_eq (n : ℕ) : height n = maxDepth n := by rw [height,logarithm_eq]; rfl

structure Valid (c : CVP.Parameters.Schedule) (n : ℕ) : Prop where
  rank : 4 ≤ n
  log : 28 ≤ ell n
  reserve : 8 ≤ padding n
  reduction : 8 * (maxDepth n + 1) ≤ cold c n
  bits : (2*maxDepth n+1)*maxDepth n+4 ≤ padding n

variable {c : CVP.Parameters.Schedule} {n m d j : ℕ} {ρ δ : ℝ}

theorem runs_iff : main c n = true ↔ Valid c n := by
  simp only [main,Bool.and_eq_true,decide_eq_true_eq,logarithm_eq,pad_eq,height_eq]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩ => ⟨a,b,d,e,f⟩,
    fun v => ⟨⟨⟨⟨v.rank,v.log⟩,v.reserve⟩,v.reduction⟩,v.bits⟩⟩

theorem Valid.large (v : Valid c n) (hc : Fits c ρ δ) : Large c n :=
  hc.large ((hc.cold_pos_iff n).mp (by have := v.reduction; omega))

theorem Valid.level (v : Valid c n) (hj : j+1 ≤ maxDepth n)
    (hd : d = hot c n ∨ d = labels c n ∨ d = cold c n) :
    (2*(j+1)+1)*(j+1)+4 ≤ padding n ∧ 8*(j+1+1) ≤ d ∧
      4*4^(j+1) ≤ (2:ℕ)^d := by
  have red := (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hj 1)).trans
    (v.reduction.trans (Depth.cold_le_scheduled hd))
  exact ⟨(Depth.depth_bits_mono hj).trans v.bits,red,Depth.four_mul_pow_le red⟩

theorem Valid.light (v : Valid c n) (hj : j ≤ maxDepth n) {W : ℝ}
    (hw : W ≤ (2:ℝ)^(2 + 7*ell n*(n/ell n^3))) :
    4*4^j*W ≤ (2:ℝ)^padding n :=
  Next.four_weight_le ((Depth.depth_bits_mono hj).trans v.bits)
    (Light.exponent_le_half_padding v.log v.reserve) hw

theorem Valid.tv (v : Valid c n) (hm : m ≤ n) (d : ℕ) :
    (Front.arrivals m d (pad n) : ℝ) * Accuracy.error n ≤ 1/(2:ℝ)^pad n/16 := by
  rw [pad_eq]
  exact Accuracy.finite v.rank hm d

theorem eventually_main (hc : Fits c ρ δ) : ∀ᶠ n in atTop, main c n = true := by
  filter_upwards [eventually_ge_atTop 4, Depth.tendsto_ell.eventually (eventually_ge_atTop 28),
    Depth.tendsto_padding.eventually (eventually_ge_atTop 8),
    Depth.eventually_maxDepth_le_cold hc, Depth.eventually_maxDepth_bits]
    with n hn he hp hr hb
  exact runs_iff.mpr ⟨hn,he,hp,hr,hb⟩

/-- Any fixed rank-only cost on the fallback is absorbed into a constant,
with no need to supply the constant or the threshold to the code. -/
theorem bounded_fallback (hc : Fits c ρ δ) (f : ℕ → ℕ) :
    ∃ K, ∀ n, main c n = false → f n ≤ K := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_main hc)
  refine ⟨(Finset.range m).sup f, fun n h => Finset.le_sup (f:=f) (Finset.mem_range.mpr ?_)⟩
  exact lt_of_not_ge (fun hn => Bool.false_ne_true (h.symm.trans (hm n hn)))

theorem fallback (hc : Fits c ρ δ) :
    ∃ K, ∀ m n, main c n = false → ∀ (A : Spec.Basis m n) (t : Fin m → ℚ),
      LinearIndependent ℚ A.col →
        Tiny.nodeCount n ≤ K ∧ ∃ z, Tiny.reply A t = Spec.answer z ∧ Spec.Nearest A t z := by
  obtain ⟨K,hK⟩ := bounded_fallback hc Tiny.nodeCount
  exact ⟨K, fun _ n h A t ha => ⟨hK n h, Tiny.reply_correct A t ha⟩⟩

end CVPRelease.Regime
