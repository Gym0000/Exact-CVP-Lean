import ExactCVP.ReleaseAuxRateSelection

/-! # Original-input inequalities for uniform families

Each pair of indices may stand for arbitrarily many original wires,
adaptive histories, layers and placements. The constants in the final
inequalities do not depend on these choices.
-/

namespace CVPRelease.AuxRate

open CVP.Parameters (Cost HasRate Schedule Fits alpha gamma beta cold hot expTwo)
open Spec (Basis cvpBits)
open LinkRate (rank_rate length_rate scale_rate const_rate mul_zero_rate succ_rate)

variable {a : Frame} {n L b : ℕ} {R B S : Cost} {r s : ℝ}

/-- The actual child count fits a linear number of bits on every build
path, with no condition on the quality of the input basis. -/
theorem child_bits (le : a.l ≤ a.n)
    (mem : a.xs ∈ (RecPlan.build RecPlan.fair a.n (6+Regime.logarithm a.n)
      a.A a.t a.Q).support) : a.xs.length.size ≤ 10*a.n+11 := by
  let d := a.batch.n-a.k
  have hd : d ≤ a.n := (Nat.sub_le ..).trans (a.rank_eq.trans_le le)
  have w : Regime.pad a.n ≤ a.n := a.args.w_le
  have log : Regime.logarithm a.n ≤ 2*a.n := a.args.ell_le
  have h := (ForestCost.build_output a.A a.t a.Q a.n (6+Regime.logarithm a.n) mem).2.2.2.2
  rw [← Regime.pad_eq] at h
  change a.xs.length.size ≤ d+5*Regime.pad a.n+4+(d+Regime.pad a.n+
    (6+Regime.logarithm a.n)+1).size at h
  have := Setup.size_self (d+Regime.pad a.n+(6+Regime.logarithm a.n)+1)
  omega

/-- External data bounds can be supplied separately. PC, incoming address
and allocation increment in this version are numerical caps, allowed to
have arbitrary finite rates. -/
def combineFields (cache data roots pc cursor inc : Cost) : Cost := fun n L =>
  cache n L + data n L + roots n L + ScalarBounds.bits (pc n L) + ScalarBounds.bits (cursor n L) +
    ScalarBounds.bits (inc n L) + (10*n+11)

variable {X D W H F : Cost}

theorem fieldBits_rate {p : ℝ} (hh : HasRate H p) :
    HasRate (fun n L => ScalarBounds.bits (H n L)) 0 := by
  simp only [ScalarBounds.bits_eq_size]
  exact LinkRate.addressBits_rate hh

theorem combineFields_rate {p q : ℝ} (hx : HasRate X 0) (hd : HasRate D 0) (hw : HasRate W 0)
    (hh : HasRate H p) (hf : HasRate F q) (hs : HasRate S s) :
    HasRate (combineFields X D W H F S) 0 :=
  ((((((hx.add hd).add hw).add (fieldBits_rate hh)).add
    (fieldBits_rate hf)).add (fieldBits_rate hs)).add
      ((scale_rate 10 rank_rate).add (const_rate 11)))

/-- The scoring descriptor automatically bounds its pointers by the old
cursor. Neither the child length nor the allocation increment is a word
bound on the contents of the chart. -/
theorem from_build {u : LinftySVP.Algorithm.Memory} (src : a.D.Sources a.f u)
    (orig : a.n = n) (le : a.l ≤ a.n)
    (mem : a.xs ∈ (RecPlan.build RecPlan.fair a.n (6+Regime.logarithm a.n)
      a.A a.t a.Q).support)
    (cache : a.cacheBits ≤ X n L) (data : a.D.width [] ≤ D n L) (root : Roots a (W n L))
    (pc : a.pc ≤ H n L) (cursor : a.f ≤ F n L) (step : a.step ≤ S n L) :
    Fields a (combineFields X D W H F S n L) := by
  have mat := Nat.size_le_size (((Nat.le_add_right ..).trans src.matrixEnd).trans cursor)
  have tar := Nat.size_le_size (((Nat.le_add_right ..).trans src.targetEnd).trans cursor)
  have ch := child_bits le mem
  have := Nat.size_le_size pc
  have := Nat.size_le_size cursor
  have := Nat.size_le_size step
  have r : W n L ≤ combineFields X D W H F S n L := by unfold combineFields; omega
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ h _ hx j => (root _ h _ hx j).trans r,?_,?_⟩
  all_goals simp only [combineFields, ScalarBounds.bits_eq_size]; omega

/-- Separate inequalities uniform in the public rank and bit length.
The last term in the cursor bound is left at its actual value. -/
theorem uniform (hr : 0 ≤ r) (q : RankRate R r) (hb : HasRate B 0) :
    ∃ k : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℕ, 0 < C ∧ ∀ n L a, Covered R B n L a →
      let allowance := (C:ℝ) * expTwo ((r+η)*n) * ((L:ℝ)+1)^k
      (a.charge:ℝ) ≤ allowance ∧
      (a.growth:ℝ) ≤ allowance + (a.batch.count:ℝ)*a.step := by
  obtain ⟨k,common⟩ := (fee_rate hr q hb).add (room_rate hr q hb)
  refine ⟨k,fun η he => ?_⟩
  obtain ⟨C,pos,bound⟩ := common η he
  refine ⟨C,pos,fun n L a h => ?_⟩
  obtain ⟨_,charge,growth⟩ := h.bounds
  have c := bound n L
  push_cast at c
  have time : (a.charge:ℝ) ≤ fee R B n L := by exact_mod_cast charge
  have room' : (a.growth:ℝ) ≤ (room R B n L:ℝ) + (a.batch.count:ℝ)*a.step := by
    exact_mod_cast growth
  exact ⟨time.trans ((le_add_of_nonneg_right (by positivity)).trans c),
    room'.trans (add_le_add_left ((le_add_of_nonneg_left (by positivity)).trans c) _)⟩

/-- A direct substitution for families of actual calls. -/
theorem actual (family : ℕ → ℕ → Frame) (valid : ∀ n L, Covered R B n L (family n L))
    (hr : 0 ≤ r) (q : RankRate R r) (hb : HasRate B 0) :
    HasRate (fun n L => (family n L).charge) r ∧
    HasRate (fun n L => (family n L).growth -
      (family n L).batch.count * (family n L).step) r ∧
    HasRate (fun n L => (family n L).batch.count) 0 ∧
    HasRate (fun n L => (family n L).batch.slots) r ∧
    HasRate (fun n L => (family n L).width) 0 :=
  ⟨(fee_rate hr q hb).mono fun n L => (valid n L).bounds.2.1,
    (room_rate hr q hb).mono fun n L =>
      Nat.sub_le_iff_le_add.mpr (valid n L).bounds.2.2,
    copies_rate.mono fun n L => (valid n L).count,
    (quota_rate q).mono fun n L => (valid n L).slots,
    (scale_rate_zero hb).mono fun n L => (valid n L).sizes.width⟩

theorem actual_space (family : ℕ → ℕ → Frame) (valid : ∀ n L, Covered R B n L (family n L))
    (hr : 0 ≤ r) (q : RankRate R r) (hb : HasRate B 0)
    (hs : HasRate (fun n L => (family n L).step) s) :
    HasRate (fun n L => (family n L).growth) (max r s) :=
  (((room_rate hr q hb).raise (le_max_left r s)).add
    ((tree_space_rate hs).raise (le_max_right r s))).mono
      fun n L => (valid n L).space (S := fun n L => (family n L).step) le_rfl

variable {c : Schedule} {ρ δ : ℝ}

/-- Hot calls allow the full grid multiplicity. Cold calls already fit
the schedule directly. Both statements concern only the auxiliary charge
and the increment outside the per-tree reservation. -/
theorem schedule (hc : Fits c ρ δ) (hb : HasRate B 0) :
    HasRate (fee (residual (cold c)) B) (1-alpha c) ∧
    HasRate (room (residual (cold c)) B) (1-alpha c) ∧
    HasRate (fun n L => JoinEnvelope.calls c n L * fee (residual (hot c)) B n L) (1-alpha c) ∧
    HasRate (fun n L => JoinEnvelope.calls c n L * room (residual (hot c)) B n L) (1-alpha c) := by
  have cold_le : 1-16*alpha c ≤ 1-alpha c := by linarith only [hc.margins.saving]
  have hot_le : beta c + (1-16*gamma c) ≤ 1-alpha c := by
    linarith only [hc.margins.trials, hc.gamma_bounds.1]
  have mult := JoinEnvelope.calls_rate hc
  exact ⟨(fee_rate (cold_nonneg hc) (cold_rank hc) hb).raise cold_le,
    (room_rate (cold_nonneg hc) (cold_rank hc) hb).raise cold_le,
    (mult.mul (fee_rate (hot_nonneg hc) (hot_rank hc) hb)).raise hot_le,
    (mult.mul (room_rate (hot_nonneg hc) (hot_rank hc) hb)).raise hot_le⟩

#print axioms child_bits
#print axioms from_build
#print axioms uniform
#print axioms actual
#print axioms actual_space
#print axioms schedule

end CVPRelease.AuxRate
