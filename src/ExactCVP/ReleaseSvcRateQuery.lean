import ExactCVP.ReleaseSvcRateBounds

/-!
# Query lengths measured at the original parameters

A selected length law can be substituted directly. For a whole family of
different lengths, the finite supremum in `Rect.queryCap` supplies a common
bound. The supremum only occurs in resource estimates.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinftySVP.Algorithm (Program)
open LinkRate (scale_rate)

variable {T l K F p pc : Cost} {ρ : ℝ}

/-- Substitute a rate-zero size law into the second argument, keeping the
original rank. Both polynomial degrees are chosen before the slack. -/
theorem reindex_rate (ht : HasRate T ρ) (hl : HasRate l 0) :
    HasRate (fun n L => T n (l n L)) ρ := by
  obtain ⟨k, hk⟩ := ht
  obtain ⟨d, hd⟩ := pow_rate (hl.add constant_one) k
  refine ⟨d, fun η hη => ?_⟩
  obtain ⟨C, hC, cost⟩ := hk (η / 2) (half_pos hη)
  obtain ⟨D, hD, size⟩ := hd (η / 2) (half_pos hη)
  refine ⟨C * D, Nat.mul_pos hC hD, fun n L => (cost n (l n L)).trans ?_⟩
  have h := size n L
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, zero_add] at h
  have pos := expTwo_pos ((ρ + η / 2) * n)
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (C : ℝ) * expTwo ((ρ + η / 2) * n))).trans_eq ?_
  rw [Nat.cast_mul, show (ρ + η) * n = (ρ + η / 2) * n + η / 2 * n by ring, expTwo_add]
  ring

/-- Pointwise evaluation at the actual wire length, with no regularity
assumption on how the running times vary between lengths. -/
theorem selected_price_rate (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits p)
    (hb : SmallBits pc) (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => Decode.price (F n L) (p n L) (pc n L) size
      (l n L) (T n (l n L))) ρ :=
  price_rate_of_bits hr hF hp hb hl (reindex_rate ht hl) size

/-- Largest query length covered by the rectangular-query estimate at K. -/
def queryWidth (K : ℕ) := 8 * (K + 1) ^ 2

theorem queryWidth_rate (hk : HasRate K 0) :
    HasRate (fun n L => queryWidth (K n L)) 0 :=
  scale_rate 8 (pow_rate (hk.add constant_one) 2)

theorem queryCap_rate (ht : HasRate T ρ) (hk : HasRate K 0) :
    HasRate (fun n L => Rect.queryCap T n (K n L)) ρ :=
  reindex_rate (Rect.queryCap_rate ht) hk

theorem le_queryCap (T : Cost) (n : ℕ) {l K : ℕ} (h : l ≤ queryWidth K) :
    T n l ≤ Rect.queryCap T n K :=
  Finset.le_sup (f := T n) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem queryCap_mono (T : Cost) (n : ℕ) {j k : ℕ} (le : j ≤ k) :
    Rect.queryCap T n j ≤ Rect.queryCap T n k := by
  apply Finset.sup_le
  intro l hl
  apply le_queryCap
  exact (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans (by unfold queryWidth; gcongr)

/-- The very same decoded price evaluated at common upper bounds. The
guest clock is maximized over lengths, never evaluated just at the endpoint. -/
noncomputable def queryPrice (S : Program) (T F p pc K : Cost) : Cost :=
  fun n L => Decode.price (F n L) (p n L) (pc n L) S.length (queryWidth (K n L))
    (Rect.queryCap T n (K n L))

theorem queryPrice_rate (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits p)
    (hb : SmallBits pc) (hk : HasRate K 0) (ht : HasRate T ρ) (S : Program) :
    HasRate (queryPrice S T F p pc K) ρ :=
  price_rate_of_bits hr hF hp hb (queryWidth_rate hk) (queryCap_rate ht hk) S.length

section Mobility

variable {m n u L : ℕ} {S : Program} {A : Spec.Basis m n} {bits : NetTape.Tape n u}
    {call : NetTape.Call m n}

/-- All legal requests preserve the original rank. The two bounds apply
to the same transmitted matrix and to any guest cost function. -/
theorem issued_bounds (T : Cost) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A u bits = .ask call) {k : ℕ}
    (hk : (Spec.svpBits A).length + u ≤ k) :
    0 < n ∧ LinearIndependent ℚ call.query.col ∧ call.query.rank = n ∧
    (Spec.svpBits call.query).length ≤ queryWidth k ∧
    T n (Spec.svpBits call.query).length ≤ Rect.queryCap T n k := by
  obtain ⟨pos, legal, rank, len, _⟩ := NetTape.prepare_legal A full ask
  have width : (Spec.svpBits call.query).length ≤ queryWidth k :=
    len.trans (by unfold queryWidth; gcongr)
  exact ⟨pos, legal, rank, width, le_queryCap T n width⟩

/-- A charge for the decoded interval alone. Padding and pivot rejection
skip this interval. Forming the query and applying the saved matrix belong
to the surrounding host. -/
def planPrice (S : Program) (T : Cost) (f src base : ℕ) : NetTape.Plan m n → ℕ
  | .ask q =>
    let l := (Spec.svpBits q.query).length
    Decode.price f src base S.length l (T n l)
  | .padding | .rejected => 0

theorem issued_price_le (S : Program) (T : Cost) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A u bits = .ask call)
    (hk : (Spec.svpBits A).length + u ≤ K n L) {f src base : ℕ}
    (hf : f ≤ F n L) (hs : src ≤ p n L) (hb : base ≤ pc n L) :
    let l := (Spec.svpBits call.query).length
    Decode.price f src base S.length l (T n l) ≤ queryPrice S T F p pc K n L := by
  obtain ⟨_, _, _, width, time⟩ := issued_bounds T full ask hk
  exact price_mono hf hs hb le_rfl width time

/-- Uniform in the tape, including padding, exhaustion and nonunit pivots. -/
theorem planPrice_le (S : Program) (T : Cost) (full : LinearIndependent ℚ A.col)
    (bits : NetTape.Tape n u) (hk : (Spec.svpBits A).length + u ≤ K n L)
    {f src base : ℕ} (hf : f ≤ F n L) (hs : src ≤ p n L) (hb : base ≤ pc n L) :
    planPrice S T f src base (NetTape.prepare A u bits) ≤ queryPrice S T F p pc K n L := by
  cases ask : NetTape.prepare A u bits with
  | padding | rejected => exact Nat.zero_le _
  | ask q => exact issued_price_le S T full ask hk hf hs hb

end Mobility

#print axioms reindex_rate
#print axioms selected_price_rate
#print axioms queryPrice_rate
#print axioms issued_bounds
#print axioms planPrice_le

end CVPRelease.SvcRate
