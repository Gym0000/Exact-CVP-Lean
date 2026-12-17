import ExactCVP.ReleaseRecLayer

/-!
# Probability of exact recursive table construction

Induction is on a public fuel bound for the number of levels. The tighter
error uses the number of columns left after the current cut. All randomness
for a forest is drawn after its child list is fixed.
-/
noncomputable section
namespace CVPRelease.RecPlan
open CVP CVP.IntegerAveraging CVP.Parameters CVP.ListCard GDD.Prob
open CVPBase RationalChart

variable {p m n b fuel : ℕ} {c : CVP.Parameters.Schedule}

theorem failure (ok : Regime.Valid c n) (b fuel : ℕ) (A : Spec.Basis p m) (t : Fin p → ℚ)
    (v : ℚ) (ready : Projector.Ready A n) (hv : 0 < v)
    (enough : m-(Projector.step A v n).cut.val < fuel) :
    eventProb (grow fair n b fuel A t v) {xs | Exact A t v n xs}ᶜ ≤
      ((m-(Projector.step A v n).cut.val : ℕ):ℝ)/(2:ℝ)^b := by
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  induction fuel generalizing m A t v with
  | zero => exact (Nat.not_lt_zero _ enough).elim
  | succ f ih =>
    have step := ready.step t hn hv
    rw [grow]
    cases move : (Projector.step A v n).variance with
    | none =>
      have done := terminal A t v n ready.independent (step.stop.mp move)
      change eventProb (PMF.pure _) _ ≤ _
      rw [eventProb,PMF.toOuterMeasure_pure_apply,ite_eq_right (show
        [fun _ => 0] ∉ {xs | Exact A t v n xs}ᶜ from fun h => h done),ENNReal.toReal_zero]
      positivity
    | some u =>
      let z := Projector.step A v n
      let r := m-z.cut.val
      let B := Projector.image A z.cut.val
      let y := projectOff A z.cut.val t
      let x := (Projector.step B u n).cut.val
      obtain ⟨proper,next⟩ := step.successor move
      have drop : r-x < r := Nat.sub_lt (Nat.sub_pos_of_lt proper) next.removes
      have smaller : r-x < f := drop.trans_le (Nat.le_of_lt_succ enough)
      have tail := ih B y u step.ready next.choice.positive smaller
      have weight : RankGap.mass (groupOf B : Set (FixedMoves.Ambient p)) (Real.sqrt u) ≤
          (2:ℝ)^(2+7*ell n*(n/ell n^3)) := by
        unfold B
        rw [Projector.groupOf_image]
        exact next.scale.mass_le
      let s := Real.sqrt v
      let q := Pick.q s n z.index
      let T := Pick.qSq v n z.index
      have sq : (T:ℝ) = q^2 := Pick.cast_qSq (Real.sq_sqrt (Rat.cast_nonneg.mpr hv.le)).symm _ _
      have localErr (xs) (hx : Exact B y u n xs) :
          eventProb (emit fair B y u T n b xs) {ys | Exact A t v n ys}ᶜ ≤ 1/(2:ℝ)^b :=
        layer B y ok step.ready next.choice.positive (Pick.q_pos step.projection.positive _ _)
          sq next.scale.le weight b hx
      refine (Lists.charge_bad (grow fair n b f B y u) (emit fair B y u T n b)
        {xs | Exact B y u n xs}ᶜ {ys | Exact A t v n ys}ᶜ
        (show (0:ℝ) ≤ 1/2^b from by positivity) (fun xs _ h => localErr xs (not_not.mp h))).trans ?_
      have small : ((r-x:ℕ):ℝ) + 1 ≤ (r:ℝ) := by exact_mod_cast drop
      refine (add_le_add_left tail _).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right small (by positivity)

theorem build_failure (ok : Regime.Valid c n) (b : ℕ) (A : Spec.Basis p m)
    (t : Fin p → ℚ) (v : ℚ) (ready : Projector.Ready A n) (hv : 0 < v) :
    eventProb (build fair n b A t v) {xs | Exact A t v n xs}ᶜ ≤ (n:ℝ)/(2:ℝ)^b := by
  have d := failure ok b (m+1) A t v ready hv (Nat.lt_succ_of_le (Nat.sub_le ..))
  exact d.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.sub_le ..).trans ready.budget)) (by positivity))

theorem confidence (ok : Regime.Valid c n) (b : ℕ) (A : Spec.Basis p m)
    (t : Fin p → ℚ) (v : ℚ) (ready : Projector.Ready A n) (hv : 0 < v) :
    1-1/(2:ℝ)^b ≤ eventProb (build fair n (b+Regime.logarithm n) A t v)
      {xs | Exact A t v n xs} := by
  have h := build_failure ok (b+Regime.logarithm n) A t v ready hv
  rw [eventProb_compl,Regime.logarithm_eq,pow_add] at h
  have le : (n:ℝ) ≤ 2^ell n := by linarith [Light.two_mul_le_pow_ell n]
  rw [Regime.logarithm_eq]
  apply sub_le_comm.mp
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  gcongr

end CVPRelease.RecPlan
