import ExactCVP.ReleaseAuxRateCounts

/-! # Rate substitution in the original rank and input length -/

namespace CVPRelease.AuxRate

open CVP.Parameters (Cost HasRate Schedule Fits alpha gamma beta cold hot expTwo)
open LinkRate (rank_rate length_rate scale_rate const_rate mul_zero_rate succ_rate)
open Spec (cvpBits Basis)
open ForestArgs (emitArgs)

/-- The only varying word bounds still needed when the index is computed
and the ambient dimension is inherited from the original input. -/
structure Fields (a : Frame) (b : ℕ) : Prop where
  matrix : a.D.matrix.size ≤ b
  target : a.D.target.size ≤ b
  cache : a.cacheBits ≤ b
  data : a.D.width [] ≤ b
  children : a.xs.length.size ≤ b
  code : a.pc.size ≤ b
  roots : Roots a b
  step : a.step.size ≤ b
  cursor : a.f.size ≤ b

/-- Account once for the actual counters at the greatest possible rank. -/
def scale (B : Cost) : Cost := fun n L =>
  B n L + L + n + Nat.pow (2*n) 3 + ScalarBounds.bits (copies n n) + (5*n+1) + 1

def fee (R B : Cost) : Cost := fun n L => (quota R n L + 1)*Unit (scale B n L)
def room (R B : Cost) : Cost := fun n L => (quota R n L + 1)*Extra (scale B n L)
def space (R B S : Cost) : Cost := fun n L => room R B n L + copies n n * S n L

variable {a : Frame} {b n L : ℕ} {R B S : Cost} {r s : ℝ}

theorem scale_rate_zero (h : HasRate B 0) : HasRate (scale B) 0 := by
  have i := HeadRate.Poly.power_rate (scale_rate 2 rank_rate) 3
  have c : HasRate (fun n _ => ScalarBounds.bits (copies n n)) 0 := by
    simp only [ScalarBounds.bits_eq_size]
    exact LinkRate.addressBits_rate copies_rate
  exact succ_rate le_rfl ((((h.add length_rate).add rank_rate).add i).add c |>.add
    (succ_rate le_rfl (scale_rate 5 rank_rate)))

theorem fee_rate (hr : 0 ≤ r) (q : RankRate R r) (h : HasRate B 0) : HasRate (fee R B) r :=
  mul_zero_rate (succ_rate hr (quota_rate q)) (Unit_rate (scale_rate_zero h))

theorem room_rate (hr : 0 ≤ r) (q : RankRate R r) (h : HasRate B 0) : HasRate (room R B) r :=
  mul_zero_rate (succ_rate hr (quota_rate q)) (Extra_rate (scale_rate_zero h))

theorem tree_space_rate (hs : HasRate S s) : HasRate (fun n L => copies n n * S n L) s := by
  simpa only [zero_add] using copies_rate.mul hs

theorem space_rate (hr : 0 ≤ r) (q : RankRate R r) (h : HasRate B 0)
    (hs : HasRate S s) (le : s ≤ r) : HasRate (space R B S) r :=
  (room_rate hr q h).add ((tree_space_rate hs).raise le)

/-- A family may contain any number of calls at the same pair of public
indices. No support predicate or geometric premises are imposed here. -/
structure Covered (R B : Cost) (n L : ℕ) (a : Frame) : Prop where
  original : a.n = n
  ambient : a.m ≤ L
  level : a.l ≤ min n (R n L)
  index : a.i ≤ (2*n)^3
  fields : Fields a (B n L)

theorem Covered.count (h : Covered R B n L a) : a.batch.count ≤ copies n n := by
  rw [a.count_eq, h.original]
  exact copies_mono n (h.level.trans (min_le_left ..))

theorem Covered.slots (h : Covered R B n L a) : a.batch.slots ≤ quota R n L := by
  rw [a.slots_eq, h.original]
  exact slots_mono n h.level

theorem Covered.cap (h : Covered R B n L a) : a.batch.cap.size ≤ 5*n+1 := by
  have := h.level.trans (min_le_left ..)
  have pad : Regime.pad n ≤ n := (emitArgs n 0 0 0).w_le
  rw [a.cap_eq, h.original, Nat.size_pow]
  omega

theorem Covered.sizes (h : Covered R B n L a) : Sizes a (scale B n L) := by
  have count := Nat.size_le_size h.count
  have cap := h.cap
  have slots : a.batch.slots.size ≤ (copies n n).size + (5*n+1) :=
    ScalarBounds.size_mul count cap
  have hl := h.level.trans (min_le_left ..)
  have hk : a.k ≤ n := a.hk.trans (a.rank_eq.trans_le hl)
  have i := h.index
  have m := h.ambient
  have orig := h.original
  have le : B n L ≤ scale B n L := by unfold scale; omega
  have f := h.fields
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, f.matrix.trans le, f.target.trans le, f.cache.trans le,
    f.data.trans le, f.children.trans le, f.code.trans le,
    fun _ mem _ row j => (f.roots _ mem _ row j).trans le,
    f.step.trans le, ?_, ?_, ?_, f.cursor.trans le⟩
  all_goals simp only [scale, ScalarBounds.bits_eq_size, Nat.pow_eq]; omega

theorem Covered.bounds (h : Covered R B n L a) :
    Estimate a (scale B n L) ∧ a.charge ≤ fee R B n L ∧
    a.growth ≤ room R B n L + a.batch.count*a.step := by
  have e := estimate h.sizes
  have le := Nat.add_le_add_right h.slots 1
  exact ⟨e, e.charge.trans (Nat.mul_le_mul_right _ le),
    e.growth.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)⟩

theorem Covered.space (h : Covered R B n L a) (step : a.step ≤ S n L) :
    a.growth ≤ AuxRate.space R B S n L :=
  h.bounds.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul h.count step) _)

/-- Use the length of the public wire before preprocessing. Even a
singular basis pays for the target column and hence for the row count. -/
theorem of_input {m : ℕ} (A : Basis m n) (t : Fin m → ℚ) (rows : a.m = m)
    (orig : a.n = n) (hn : 0 < n) (level : a.l ≤ min n (R n (cvpBits A t).length))
    (index : a.i = (Projector.step a.A a.Q a.n).index)
    (fields : Fields a (B n (cvpBits A t).length)) :
    Covered R B n (cvpBits A t).length a := by
  have hm := (Wire.cvpBits_bounds A t).entryCount
  refine ⟨orig, by omega, level, ?_, fields⟩
  rw [index, orig]
  exact (ForestArgs.chosen_index a.A a.Q hn).2.trans
    (Nat.pow_le_pow_left (emitArgs n 0 0 0).ell_le 3)

/-- A filtered scale supplies the rank bound for the first auxiliary
layer and for every subsequent layer below it. -/
theorem of_position {m : ℕ} {d : ℕ → ℕ} (A : Basis m n) (t : Fin m → ℚ)
    {G : Basis m n} {q : ℚ} (mem : q ∈ GridSolve.positions G (d n))
    (down : a.l ≤ n-(Projector.step G q n).cut.val) (rows : a.m = m)
    (orig : a.n = n) (hn : 0 < n) (index : a.i = (Projector.step a.A a.Q a.n).index)
    (fields : Fields a (B n (cvpBits A t).length)) :
    Covered (residual d) B n (cvpBits A t).length a :=
  of_input A t rows orig hn (le_min (down.trans (Nat.sub_le ..)) (truncated mem down)) index fields

#print axioms scale
#print axioms quota
#print axioms fee
#print axioms scale_rate_zero
#print axioms fee_rate
#print axioms room_rate
#print axioms space_rate
#print axioms Covered.bounds
#print axioms of_position

end CVPRelease.AuxRate
