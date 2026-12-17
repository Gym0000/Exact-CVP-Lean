module

public import CVP.PoissonSplit
public import CVP.PoissonMoments

/-!
# Independent ordered subtrees

On a PMF with factorized masses, swapping one route with a fresh draw
preserves the product measure. Swapping a whole block between two copies
gives independence of disjoint subtrees, for arbitrary deterministic
functions of their internally ordered records.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open PairMoments Finset
open scoped ENNReal NNReal

variable {α β γ ι : Type*}

private theorem tensor_reindex (p : PMF α) (q : PMF β)
    (e : (α × β) ≃ (α × β)) (mass : ∀ z, p (e z).1 * q (e z).2 = p z.1 * q z.2)
    (f : α → β → ℝ≥0∞) :
    tensor p q f = tensor p q (fun x y => f (e (x, y)).1 (e (x, y)).2) := by
  let w := fun z : α × β => (p z.1 * q z.2) * f z.1 z.2
  have he := (e.tsum_eq w).symm
  have form (g : α → β → ℝ≥0∞) :
      tensor p q g = ∑' z : α × β, (p z.1 * q z.2) * g z.1 z.2 := by
    rw [tsum_prod (f := fun x y => p x * q y * g x y)]
    simp only [tensor, avg, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [form, form]
  exact he.trans (tsum_congr fun z => by unfold w; rw [mass])

variable [DecidableEq ι] [Fintype ι]

private def swapOne (i : ι) : (α × (ι → α)) ≃ (α × (ι → α)) where
  toFun z := (z.2 i, Function.update z.2 i z.1)
  invFun z := (z.2 i, Function.update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

/-- Resampling coordinate i independently does not change this law. -/
theorem refresh (p : PMF α) (q : PMF (ι → α)) (mass : ∀ xs, q xs = ∏ i, p (xs i))
    (i : ι) (f : (ι → α) → ℝ≥0∞) :
    avg q f = tensor p q (fun x xs => f (Function.update xs i x)) := by
  have balance (z : α × (ι → α)) :
      p (swapOne i z).1 * q (swapOne i z).2 = p z.1 * q z.2 := by
    change p (z.2 i) * q (Function.update z.2 i z.1) = _
    rw [mass, mass, ← mul_prod_erase univ (fun j => p (Function.update z.2 i z.1 j))
      (mem_univ i), ← mul_prod_erase univ (fun j => p (z.2 j)) (mem_univ i),
      Function.update_self, mul_left_comm]
    congr 2
    exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  exact (avg_const p (avg q f)).symm.trans (tensor_reindex p q (swapOne i) balance (fun _ => f))

theorem marginal (p : PMF α) (q : PMF (ι → α)) (mass : ∀ xs, q xs = ∏ i, p (xs i))
    (i : ι) (f : α → ℝ≥0∞) : avg q (fun xs => f (xs i)) = avg p f := by
  rw [refresh p q mass i]
  simp only [tensor, Function.update_self, avg_const]

theorem pair_marginal (p : PMF α) (q : PMF (ι → α)) (mass : ∀ xs, q xs = ∏ i, p (xs i))
    {i j : ι} (hij : i ≠ j) (f : α → α → ℝ≥0∞) :
    avg q (fun xs => f (xs i) (xs j)) = tensor p p f := by
  rw [refresh p q mass i]
  simp only [tensor, Function.update_self, Function.update_of_ne (Ne.symm hij)]
  exact congrArg (avg p) (funext fun x => marginal p q mass j (f x))

private def mix (s : Finset ι) (x y : ι → α) (i : ι) := if i ∈ s then y i else x i

private def swapBlock (s : Finset ι) : ((ι → α) × (ι → α)) ≃ ((ι → α) × (ι → α)) where
  toFun z := (mix s z.1 z.2, mix s z.2 z.1)
  invFun z := (mix s z.1 z.2, mix s z.2 z.1)
  left_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [mix, h]
  right_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [mix, h]

/-- Two functions may inspect arbitrarily many lists in their respective
blocks. Neither independence of values within one function nor identical
functions on the two blocks is required. -/
theorem block_marginal (p : PMF α) (q : PMF (ι → α)) (mass : ∀ xs, q xs = ∏ i, p (xs i))
    {s t : Finset ι} (disj : Disjoint s t)
    (F : (ι → α) → β) (G : (ι → α) → γ)
    (hF : ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i ∈ t, x i = y i) → G x = G y)
    (f : β → γ → ℝ≥0∞) :
    avg q (fun x => f (F x) (G x)) = tensor (q.map F) (q.map G) f := by
  have balance (z : (ι → α) × (ι → α)) :
      q (swapBlock t z).1 * q (swapBlock t z).2 = q z.1 * q z.2 := by
    simp only [mass, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ t <;> simp [swapBlock, mix, h, mul_comm]
  have hf (x y : ι → α) : F (mix t x y) = F x :=
    hF _ _ (fun i hi => ite_eq_right (Finset.disjoint_left.mp disj hi))
  have hg (x y : ι → α) : G (mix t x y) = G y :=
    hG _ _ (fun _ hi => ite_eq_left hi)
  have he (x y : ι → α) : (swapBlock t (x, y)).1 = mix t x y := rfl
  have e := tensor_reindex q q (swapBlock t) balance (fun x _ => f (F x) (G x))
  simpa only [he, tensor, avg_const, avg_map, hf, hg] using e

/-- Product tests can be processed one coordinate at a time. -/
theorem product_test (p : PMF α) (q : PMF (ι → α)) (mass : ∀ xs, q xs = ∏ i, p (xs i))
    (g : ι → α → ℝ≥0∞) (s : Finset ι) :
    avg q (fun xs => ∏ i ∈ s, g i (xs i)) = ∏ i ∈ s, avg p (g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, avg_const]
  | @insert i s hi ih =>
    rw [refresh p q mass i]
    have rest (x : α) (xs : ι → α) :
        (∏ j ∈ s, g j (Function.update xs i x j)) = ∏ j ∈ s, g j (xs j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    simp only [tensor, prod_insert hi, Function.update_self, rest, avg_const_mul, ih, avg_mul]

private theorem avg_indicator (p : PMF α) (F : α → β) (y : β) [DecidableEq β] :
    avg p (fun x => if y = F x then 1 else 0) = p.map F y := by
  rw [avg, PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases h : y = F x <;> simp [h]

/-- Deterministic, route-dependent processing preserves the product PMF. -/
theorem product_map (p : PMF α) (q : PMF (ι → α)) (mass : ∀ xs, q xs = ∏ i, p (xs i))
    (F : ι → α → β) (ys : ι → β) :
    (q.map (fun xs i => F i (xs i))) ys = ∏ i, p.map (F i) (ys i) := by
  classical
  rw [← avg_indicator]
  let g (i : ι) (x : α) : ℝ≥0∞ := if ys i = F i x then 1 else 0
  have test (xs : ι → α) :
      (if ys = (fun i => F i (xs i)) then (1 : ℝ≥0∞) else 0) = ∏ i, g i (xs i) := by
    by_cases h : ys = (fun i => F i (xs i))
    · rw [ite_eq_left h]
      exact (prod_eq_one (fun i _ => ite_eq_left (congrFun h i))).symm
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  simp only [test]
  rw [product_test p q mass g]
  apply prod_congr rfl
  intro i _
  exact avg_indicator p (F i) (ys i)

variable [Nonempty ι]

/-- Marginalization of a single route, without any finiteness condition on the alphabet. -/
theorem split_avg_one (r : ℝ≥0) (p : PMF α) (i : ι) (f : List α → ℝ≥0∞) :
    avg (stream (↑(Fintype.card ι) * r) (tagged ι p)) (fun xs => f (split xs i)) =
      avg (stream r p) f := by
  exact (avg_map _ split (fun xs => f (xs i))).symm.trans
    (marginal (stream r p) _ (split_uniform r p) i f)

/-- The two inputs of an arbitrary pairing group are independent as
ordered lists, so the tensor expectation can be used for any edge test. -/
theorem split_avg_pair (r : ℝ≥0) (p : PMF α) {i j : ι} (hij : i ≠ j)
    (f : List α → List α → ℝ≥0∞) :
    avg (stream (↑(Fintype.card ι) * r) (tagged ι p)) (fun xs => f (split xs i) (split xs j)) =
      tensor (stream r p) (stream r p) f := by
  exact (avg_map _ split (fun xs => f (xs i) (xs j))).symm.trans
    (pair_marginal (stream r p) _ (split_uniform r p) hij f)

theorem split_processed (r : ℝ≥0) (p : PMF α) (F : ι → List α → β) (ys : ι → β) :
    ((stream (↑(Fintype.card ι) * r) (tagged ι p)).map (fun xs i => F i (split xs i))) ys =
      ∏ i, (stream r p).map (F i) (ys i) := by
  simpa only [PMF.map_comp, Function.comp_def] using
    product_map (stream r p) _ (split_uniform r p) F ys

theorem split_blocks (r : ℝ≥0) (p : PMF α) {s t : Finset ι} (disj : Disjoint s t)
    (F : (ι → List α) → β) (G : (ι → List α) → γ)
    (hF : ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i ∈ t, x i = y i) → G x = G y)
    (f : β → γ → ℝ≥0∞) :
    let law := stream (↑(Fintype.card ι) * r) (tagged ι p)
    avg law (fun xs => f (F (split xs)) (G (split xs))) =
      tensor (law.map (F ∘ split)) (law.map (G ∘ split)) f := by
  simpa only [avg_map, PMF.map_comp] using
    block_marginal (stream r p) _ (split_uniform r p) disj F G hF hG f

end CVP.Poisson
