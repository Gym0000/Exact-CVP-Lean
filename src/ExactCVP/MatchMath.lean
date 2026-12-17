import Mathlib

/-!
# Matching ordered positions by bucket

The lists store indices into the two tables. Equal values at distinct positions
retain their multiplicity, and the two indices of a match may coincide.
-/

namespace Pilot

variable {u k : ℕ}

/-- Positions of the entries with label `c`, in table order. -/
def ids (f : Fin u → ℕ) (c : ℕ) : List (Fin u) :=
  (List.finRange u).filter fun i => f i == c

/-- Scan the buckets in increasing order, taking the ordered product in each. -/
def pairs (C : ℕ) (f g : Fin u → ℕ) : List (Fin u × Fin u) :=
  (List.range C).flatMap fun c => (ids f c).product (ids g c)

/-- Number of ordered pairs visited by the bucket scan. -/
def cost (C : ℕ) (f g : Fin u → ℕ) : ℕ :=
  ∑ c ∈ Finset.range C, (ids f c).length * (ids g c).length

@[simp]
theorem mem_ids {f : Fin u → ℕ} {c : ℕ} {i : Fin u} :
    i ∈ ids f c ↔ f i = c := by
  simp [ids]

theorem nodup_ids (f : Fin u → ℕ) (c : ℕ) : (ids f c).Nodup :=
  (List.nodup_finRange u).filter _

private theorem mem_bucket {f g : Fin u → ℕ} {c : ℕ} {i j : Fin u} :
    (i, j) ∈ (ids f c).product (ids g c) ↔ f i = c ∧ g j = c :=
  List.mem_product.trans (and_congr mem_ids mem_ids)

theorem nodup_pairs (C : ℕ) (f g : Fin u → ℕ) : (pairs C f g).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => (nodup_ids f c).product (nodup_ids g c), ?_⟩
  refine List.nodup_range.imp ?_
  intro c d hcd
  rintro ⟨i, j⟩ hc hd
  exact hcd ((mem_bucket.mp hc).1.symm.trans (mem_bucket.mp hd).1)

theorem length_pairs (C : ℕ) (f g : Fin u → ℕ) :
    (pairs C f g).length = cost C f g := by
  unfold pairs cost
  rw [List.length_flatMap, ← List.toFinset_range C, List.sum_toFinset _ List.nodup_range]
  exact congrArg List.sum (List.map_congr_left fun c _ => List.length_product _ _)

theorem mem_pairs_iff {C : ℕ} {f g : Fin u → ℕ} {i j : Fin u} :
    (i, j) ∈ pairs C f g ↔ f i < C ∧ f i = g j := by
  simp only [pairs, List.mem_flatMap, List.mem_range, mem_bucket]
  constructor
  · rintro ⟨c, hc, hi, hj⟩
    exact ⟨hi.trans_lt hc, hi.trans hj.symm⟩
  · exact fun ⟨hi, h⟩ => ⟨f i, hi, rfl, h.symm⟩

/-- A bound on just the left position suffices. -/
theorem mem_pairs {C : ℕ} {f g : Fin u → ℕ} {i j : Fin u} (hi : f i < C) :
    (i, j) ∈ pairs C f g ↔ f i = g j :=
  mem_pairs_iff.trans (and_iff_right hi)

theorem pairs_toFinset {C : ℕ} (f g : Fin u → ℕ) (hf : ∀ i, f i < C) :
    (pairs C f g).toFinset =
      Finset.univ.filter (fun p : Fin u × Fin u => f p.1 = g p.2) := by
  ext ⟨i, j⟩
  simp only [List.mem_toFinset, mem_pairs (hf i), Finset.mem_filter, Finset.mem_univ, true_and]

theorem cost_eq_card_filter {C : ℕ} (f g : Fin u → ℕ) (hf : ∀ i, f i < C) :
    cost C f g = (Finset.univ.filter (fun p : Fin u × Fin u => f p.1 = g p.2)).card := by
  rw [← pairs_toFinset f g hf, List.toFinset_card_of_nodup (nodup_pairs C f g), length_pairs]

section Xor

private theorem eq_xor_iff (a b η : ℕ) : a = b ^^^ η ↔ a ^^^ b = η := by
  rw [Nat.xor_comm a b]
  constructor
  · intro h
    rw [h, Nat.xor_xor_cancel_left]
  · intro h
    rw [← h, Nat.xor_xor_cancel_left]

/-- The unique offset selecting this ordered pair is the xor of its labels. -/
theorem mem_pairs_xor {C : ℕ} {f : Fin u → ℕ} {i j : Fin u} {η : ℕ} (hi : f i < C) :
    (i, j) ∈ pairs C f (fun j => f j ^^^ η) ↔ f i ^^^ f j = η :=
  (mem_pairs hi).trans (eq_xor_iff _ _ _)

theorem cost_xor_eq_card {C : ℕ} (f : Fin u → ℕ) (hf : ∀ i, f i < C) (η : ℕ) :
    cost C f (fun j => f j ^^^ η) =
      (Finset.univ.filter (fun p : Fin u × Fin u => f p.1 ^^^ f p.2 = η)).card := by
  rw [cost_eq_card_filter _ _ hf]
  simp only [eq_xor_iff]

/-- The offsets partition all ordered pairs, including the diagonal at offset zero. -/
theorem sum_cost_xor (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k) :
    (∑ η ∈ Finset.range (2 ^ k), cost (2 ^ k) f (fun j => f j ^^^ η)) = u * u := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.range (2 ^ k))
    (f := fun p : Fin u × Fin u => f p.1 ^^^ f p.2)
    (fun p _ => Finset.mem_range.mpr (Nat.xor_lt_two_pow (hf p.1) (hf p.2)))
  simp only [cost_xor_eq_card f hf, ← h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Exact mean for a uniform offset. -/
theorem expect_cost_xor (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k) :
    (Finset.range (2 ^ k)).expect (fun η => (cost (2 ^ k) f (fun j => f j ^^^ η) : ℚ)) =
      (u : ℚ) * u / 2 ^ k := by
  rw [Finset.expect_eq_sum_div_card, ← Nat.cast_sum, sum_cost_xor f hf, Finset.card_range]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem log_cost_bound (hk : k = Nat.log 2 u) : u * u ≤ 2 * u * 2 ^ k := by
  have h := (Nat.lt_pow_succ_log_self (b := 2) (by decide) u).le
  rw [← hk, pow_succ] at h
  calc
    u * u ≤ u * (2 ^ k * 2) := Nat.mul_le_mul_left u h
    _ = 2 * u * 2 ^ k := by ac_rfl

/-- Denominator-free mean bound. This also covers the empty table. -/
theorem sum_cost_xor_log_le (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k) (hk : k = Nat.log 2 u) :
    (∑ η ∈ Finset.range (2 ^ k), cost (2 ^ k) f (fun j => f j ^^^ η)) ≤ 2 * u * 2 ^ k :=
  (sum_cost_xor f hf).trans_le (log_cost_bound hk)

theorem expect_cost_xor_log_le (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k)
    (hk : k = Nat.log 2 u) :
    (Finset.range (2 ^ k)).expect (fun η => (cost (2 ^ k) f (fun j => f j ^^^ η) : ℚ)) ≤
      2 * (u : ℚ) := by
  rw [expect_cost_xor f hf, div_le_iff₀ (by positivity)]
  exact_mod_cast log_cost_bound hk

/-- Counting form of the tail bound, before specializing the number of buckets. -/
theorem cost_xor_tail (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k) (Q : ℕ) :
    ((Finset.range (2 ^ k)).filter fun η => Q ≤ cost (2 ^ k) f (fun j => f j ^^^ η)).card * Q ≤
      u * u := by
  let w := fun η => cost (2 ^ k) f (fun j => f j ^^^ η)
  let s := Finset.range (2 ^ k)
  let t := s.filter fun η => Q ≤ w η
  calc
    t.card * Q = ∑ _η ∈ t, Q := (Finset.sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ η ∈ t, w η := Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2
    _ ≤ ∑ η ∈ s, w η := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = u * u := sum_cost_xor f hf

theorem cost_xor_tail_log (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k)
    (hk : k = Nat.log 2 u) (Q : ℕ) :
    ((Finset.range (2 ^ k)).filter fun η => Q ≤ cost (2 ^ k) f (fun j => f j ^^^ η)).card * Q ≤
      2 * u * 2 ^ k :=
  (cost_xor_tail f hf Q).trans (log_cost_bound hk)

/-- A scan exceeding a budget of `Q` visits at least `Q + 1` pairs. -/
theorem cost_xor_tail_gt_log (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k)
    (hk : k = Nat.log 2 u) (Q : ℕ) :
    ((Finset.range (2 ^ k)).filter fun η => Q < cost (2 ^ k) f (fun j => f j ^^^ η)).card *
      (Q + 1) ≤ 2 * u * 2 ^ k := by
  simpa only [Nat.succ_le_iff] using cost_xor_tail_log f hf hk (Q + 1)

/-- For a uniform offset, `Pr[cost ≥ Q] * Q ≤ 2 * u`, even at `Q = 0`. -/
theorem prob_cost_xor_ge_mul_le (f : Fin u → ℕ) (hf : ∀ i, f i < 2 ^ k)
    (hk : k = Nat.log 2 u) (Q : ℕ) :
    (((Finset.range (2 ^ k)).filter fun η => Q ≤ cost (2 ^ k) f (fun j => f j ^^^ η)).card : ℚ) /
      2 ^ k * Q ≤ 2 * (u : ℚ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact_mod_cast cost_xor_tail_log f hf hk Q

end Xor

section BigEndian

/-! The coordinates have type `ZMod 2`, as in `CVP.BinaryFiber.Bit`. -/

/-- Read coordinate zero first, appending each new bit at the low end. -/
def bitsBE (x : Fin k → ZMod 2) : ℕ :=
  (List.ofFn x).foldl (fun n b => 2 * n + b.val) 0

@[simp]
theorem bitsBE_empty (x : Fin 0 → ZMod 2) : bitsBE x = 0 := by
  simp [bitsBE]

private theorem bit_toNat : ∀ b : ZMod 2, (b == 1).toNat = b.val := by decide

private theorem bit_add : ∀ a b : ZMod 2, (a + b == 1) = ((a == 1) != (b == 1)) := by
  decide

theorem bitsBE_succ (x : Fin (k + 1) → ZMod 2) :
    bitsBE x = Nat.bit (x (Fin.last k) == 1) (bitsBE fun i : Fin k => x i.castSucc) := by
  unfold bitsBE
  rw [List.ofFn_succ' x, List.concat_eq_append, List.foldl_concat, Nat.bit_val, bit_toNat]

theorem bitsBE_lt (x : Fin k → ZMod 2) : bitsBE x < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bitsBE_succ, pow_succ']
    exact Nat.bit_lt_bit _ false (ih fun i => x i.castSucc)

/-- Addition of binary coordinate vectors is xor of their big-endian encodings. -/
theorem bitsBE_add (x y : Fin k → ZMod 2) :
    bitsBE (x + y) = bitsBE x ^^^ bitsBE y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bitsBE_succ (x + y), bitsBE_succ x, bitsBE_succ y, Nat.xor_bit, Pi.add_apply, bit_add]
    exact congrArg (Nat.bit _) (ih (fun i => x i.castSucc) (fun i => y i.castSucc))

theorem bitsBE_injective : Function.Injective (@bitsBE k) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro x y h
    rw [bitsBE_succ x, bitsBE_succ y] at h
    have hlast := congrArg Nat.bodd h
    have hinit := congrArg Nat.div2 h
    simp only [Nat.bodd_bit] at hlast
    simp only [Nat.div2_bit] at hinit
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun (ih hinit) j) i
    apply ZMod.val_injective 2
    rw [← bit_toNat, ← bit_toNat, hlast]

/-- All offsets of width `k` occur exactly once among the encoded vectors. -/
noncomputable def bitsBEEquiv (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (fun x => ⟨bitsBE x, bitsBE_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bitsBE_injective (congrArg Fin.val h), by simp [ZMod.card]⟩)

@[simp]
theorem bitsBEEquiv_val (x : Fin k → ZMod 2) : (bitsBEEquiv k x).val = bitsBE x := rfl

theorem sum_bitsBE {M : Type*} [AddCommMonoid M] (k : ℕ) (w : ℕ → M) :
    (∑ η : Fin k → ZMod 2, w (bitsBE η)) = ∑ n ∈ Finset.range (2 ^ k), w n := by
  rw [Finset.sum_range]
  exact (bitsBEEquiv k).sum_comp (fun η => w η.val)

/-- The integer scan selects exactly the position pairs satisfying the vector equation. -/
theorem mem_pairs_bitsBE (x : Fin u → Fin k → ZMod 2) (η : Fin k → ZMod 2) (i j : Fin u) :
    (i, j) ∈ pairs (2 ^ k) (fun a => bitsBE (x a)) (fun b => bitsBE (x b) ^^^ bitsBE η) ↔
      x i = x j + η := by
  rw [mem_pairs (f := fun a => bitsBE (x a)) (i := i) (bitsBE_lt (x i)),
    ← bitsBE_add, bitsBE_injective.eq_iff]

theorem cost_bitsBE_eq_card_filter (x : Fin u → Fin k → ZMod 2) (η : Fin k → ZMod 2) :
    cost (2 ^ k) (fun i => bitsBE (x i)) (fun j => bitsBE (x j) ^^^ bitsBE η) =
      (Finset.univ.filter (fun p : Fin u × Fin u => x p.1 = x p.2 + η)).card := by
  rw [cost_eq_card_filter _ _ (fun i => bitsBE_lt (x i))]
  simp only [← bitsBE_add, bitsBE_injective.eq_iff]

theorem sum_cost_bitsBE (x : Fin u → Fin k → ZMod 2) :
    (∑ η : Fin k → ZMod 2,
      cost (2 ^ k) (fun i => bitsBE (x i)) (fun j => bitsBE (x j + η))) = u * u := by
  let f := fun i => bitsBE (x i)
  simp_rw [bitsBE_add]
  rw [sum_bitsBE k (fun n => cost (2 ^ k) f (fun j => f j ^^^ n))]
  exact sum_cost_xor f (fun i => bitsBE_lt (x i))

end BigEndian

end Pilot
