import ExactCVP.ReleaseRootFeeScalar

/-! # Rates of the scalar expressions and the sparse allocation threshold -/
namespace CVPRelease.RootFee

open CVP.Parameters (Cost HasRate expTwo expTwo_add expTwo_le expTwo_nat expTwo_pos)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate length_rate succ_rate)
open FinishRate (size_rate)

variable {W M R K : Cost} {r : ℝ}

theorem reload_rate (h : HasRate W 0) :
    HasRate (fun n L => reloadUnit (W n L)) 0 := by
  have a := h.add (const_rate 5)
  have b := ((scale_rate 17 h).add a).add (const_rate 3)
  simp only [reloadUnit,Nat.pow_eq,sq]
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 a)).add
    (mul_zero_rate b b)) (const_rate 46)

theorem refresh_rate (h : HasRate W 0) :
    HasRate (fun n L => refreshUnit (W n L)) 0 := by
  have a := (scale_rate 4 h).add (const_rate 12)
  simp only [refreshUnit,Nat.pow_eq,sq]
  exact mul_zero_rate ((const_rate 28).add (mul_zero_rate a a)) (const_rate 5)

theorem pick_rate (h : HasRate W 0) :
    HasRate (fun n L => pickUnit (W n L)) 0 := by
  have a := (scale_rate 20 h).add (const_rate 49)
  have b := (scale_rate 35 h).add (const_rate 67)
  have d := h.add (const_rate 1)
  simp only [pickUnit,Nat.pow_eq,sq]
  exact mul_zero_rate (mul_zero_rate (scale_rate 80 d) d)
    (((const_rate 1).add (scale_rate 3 a)).add (mul_zero_rate b b))

theorem hotFee_rate (pos : 0 ≤ r) (hm : HasRate M r) (hw : HasRate W 0) :
    HasRate (fun n L => hotFee (M n L) (W n L)) r :=
  ((reload_rate hw).raise pos).add (mul_zero_rate hm (FuelRate.unit_rate (hw.add (const_rate 9))))

theorem coldFee_rate (pos : 0 ≤ r) (hm : HasRate M r) (hr : HasRate R r) (hw : HasRate W 0) :
    HasRate (fun n L => coldFee (M n L) (R n L) (W n L)) r :=
  ((hotFee_rate pos hm hw).add ((refresh_rate hw).raise pos)).add
    (mul_zero_rate (succ_rate pos hr) (pick_rate hw))

/-- The nonsparse part grows linearly in the two list counts even when
the list is empty or the dimension is zero. -/
theorem extra_rate (pos : 0 ≤ r) (hr : HasRate R r) (hk : HasRate K r) :
    HasRate (fun n L => extra L n (R n L) (K n L)) r := by
  have n := rank_rate.raise pos
  have rows := length_rate.raise pos
  have mat := mul_zero_rate rows rank_rate
  have rn := mul_zero_rate hr rank_rate
  have k := succ_rate pos hk
  have a := ((rn.add k).add ((const_rate 10).raise pos)).add (mul_zero_rate k rank_rate)
  have b := ((((a.add n).add mat).add rows).add n).add (mul_zero_rate hk rank_rate)
  exact ((b.add (scale_rate 5 hr)).add (scale_rate 2 rn)).add (((n.add rn).add hr).add n)

theorem power_rate : HasRate (fun n _ => Nat.pow 2 n) 1 := by
  refine ⟨0,fun η he => ⟨1,by decide,fun n L => ?_⟩⟩
  dsimp only
  rw [Nat.pow_eq,Nat.cast_pow,Nat.cast_ofNat,← expTwo_nat,Nat.cast_one,one_mul,pow_zero,mul_one]
  exact expTwo_le (by linarith only [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)])

theorem reserve_rate (pos : 0 ≤ r) (hr : HasRate R r) (hk : HasRate K r)
    (pow : HasRate (fun n _ => Nat.pow 2 n) r) :
    HasRate (fun n L => reserve L n (R n L) (K n L)) r :=
  (scale_rate 3 pow).add (extra_rate pos hr hk)

/-- Binary width of the end pointer given only the width of the old cursor. -/
def endBits (cursor allocation : ℕ) := cursor + Moves.bits allocation + 1

theorem endBits_le {f z a b : ℕ} (hf : f.size ≤ b) (hz : z - f ≤ a) :
    z.size ≤ endBits b a := by
  have le : z ≤ f+a := by omega
  rw [endBits,Moves.bits_eq]
  exact (Nat.size_le_size le).trans ((FinishRate.size_add ..).trans (by omega))

theorem endBits_rate (hw : HasRate W 0) (ha : HasRate M r) :
    HasRate (fun n L => endBits (W n L) (M n L)) 0 := by
  simp only [endBits,Moves.bits_eq]
  exact (hw.add (size_rate ha)).add (const_rate 1)

/-- A cost dominating the sparse intervals at every rank must allow
exponent one. The input length argument can be fixed to zero. -/
theorem power_required (h : HasRate M r) (low : ∀ n, Nat.pow 2 n ≤ M n 0) : 1 ≤ r := by
  by_contra! small
  let η := (1-r)/2
  have pos : 0 < η := by unfold η; linarith
  obtain ⟨k,hk⟩ := h
  obtain ⟨C,_,bound⟩ := hk η pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((C : ℝ)/η)
  have large : (C:ℝ) < η*n := by rw [mul_comm]; exact (div_lt_iff₀ pos).mp hn
  have lim : expTwo n ≤ C * expTwo ((r+η)*n) := by
    have le := (Nat.cast_le (α := ℝ)).mpr (low n)
    rw [Nat.pow_eq,Nat.cast_pow,Nat.cast_ofNat,← expTwo_nat] at le
    simpa using le.trans (bound n 0)
  have bigger : (C:ℝ) < expTwo (η*n) := by
    apply lt_of_lt_of_le _ (expTwo_le large.le)
    rw [expTwo_nat]
    exact_mod_cast Nat.lt_two_pow_self (n := C)
  have split : expTwo n = expTwo (η*n) * expTwo ((r+η)*n) := by
    rw [← expTwo_add]
    congr 1
    unfold η
    ring
  rw [split] at lim
  exact (not_lt_of_ge lim) (mul_lt_mul_of_pos_right bigger (expTwo_pos _))

theorem admissible_power :
    HasRate (fun n _ => Nat.pow 2 n) r ↔ 1 ≤ r :=
  ⟨fun h => power_required h (fun _ => le_rfl),fun h => power_rate.raise h⟩

/-- Even the smaller of the two physical increments has the lower bound. -/
theorem allocation_required (h : HasRate M r)
    (instances : ∀ n, ∃ (m : ℕ) (D : RootReturn.Data m n) (B F : ℕ) (raw : List (Spec.Coeff n)),
      (D.site B F raw).free - F ≤ M n 0 ∨
        DirectPick.finish (D.site B F raw) (D.out raw).length n - F ≤ M n 0) :
    1 ≤ r := by
  apply power_required h
  intro n
  obtain ⟨m,D,B,F,raw,le⟩ := instances n
  obtain ⟨_,_,lo,mid,_⟩ := increments D B F raw
  have t : Nat.pow 2 n ≤ dictionaries n := Nat.le_mul_of_pos_left _ (by decide)
  exact (t.trans lo).trans (le.elim id mid.trans)

#print axioms endBits
#print axioms hotFee_rate
#print axioms coldFee_rate
#print axioms reserve_rate
#print axioms admissible_power
#print axioms allocation_required

end CVPRelease.RootFee
