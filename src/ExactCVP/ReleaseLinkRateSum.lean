import ExactCVP.ReleaseLinkRateCosts

/-!
# Summation at the original rate

The index set and per-call costs may vary with both size arguments.
A bound on the original sum suffices for the compiled sum. We never
multiply the number of calls by a worst-case running time.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm Guest Simulation

variable {r b p : ℝ} {f g B pc : Cost} {ι : Type*}

theorem sum_rate (I : Finset ι) (fee : ι → Cost)
    (h : ∀ i ∈ I, HasRate (fee i) r) :
    HasRate (fun n L => ∑ i ∈ I, fee i n L) r := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, fun η _ => ⟨1, one_pos, fun n L => ?_⟩⟩
    simp only [Finset.sum_empty, Nat.cast_zero, pow_zero, mul_one, Nat.cast_one, one_mul]
    exact (expTwo_pos _).le
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A common zero-rate factor can be taken outside a sum even if no
individual summand is specified by a computable function. -/
theorem sum_overhead_rate (I : ℕ → ℕ → Finset ι) (orig paid : ℕ → ℕ → ι → ℕ)
    (hs : HasRate (fun n L => ∑ i ∈ I n L, orig n L i) r)
    (hg : HasRate g 0)
    (bound : ∀ n L, ∀ i ∈ I n L, paid n L i ≤ orig n L i * g n L) :
    HasRate (fun n L => ∑ i ∈ I n L, paid n L i) r :=
  (mul_zero_rate hs hg).mono fun n L => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (bound n L)

/-- A prefix sum over *smaller ranks* uses the original rank in its
exponential. The polynomial degree stays independent of the slack. -/
theorem rank_sum_rate (hr : 0 ≤ r) (hf : HasRate f r) :
    HasRate (fun n L => ∑ i ∈ Finset.range (n+1), f i L) r := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨j,u⟩ := succ_rate le_rfl rank_rate
  refine ⟨k+j, fun η hη => ?_⟩
  obtain ⟨C,hC,hf⟩ := h (η/2) (half_pos hη)
  obtain ⟨D,hD,hn⟩ := u (η/2) (half_pos hη)
  refine ⟨D*C, Nat.mul_pos hD hC, fun n L => ?_⟩
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), C * expTwo ((r+η/2)*n) * ((L:ℝ)+1)^k := by
      refine Finset.sum_le_sum fun i hi => (hf i L).trans ?_
      have le : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (expTwo_le (mul_le_mul_of_nonneg_left le (by positivity))) (Nat.cast_nonneg _))
          (by positivity)
    _ = ((n+1:ℕ) : ℝ) * (C * expTwo ((r+η/2)*n) * ((L:ℝ)+1)^k) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have := expTwo_pos ((r+η/2)*n)
      refine (mul_le_mul_of_nonneg_right (hn n L) (by positivity :
        0 ≤ C * expTwo ((r+η/2)*n) * ((L:ℝ)+1)^k)).trans_eq ?_
      rw [Nat.cast_mul, pow_add,
        show (r+η)*n = (0+η/2)*n + (r+η/2)*n by ring, expTwo_add]
      ring

/-- Summing over all shorter input lengths costs one polynomial degree.
No monotonicity of the fee itself is required. -/
theorem length_sum_rate (hf : HasRate f r) :
    HasRate (fun n L => ∑ j ∈ Finset.range (L+1), f n j) r := by
  obtain ⟨k,h⟩ := hf
  refine ⟨k+1,fun η hη => ?_⟩
  obtain ⟨C,pos,u⟩ := h η hη
  refine ⟨C,pos,fun n L => ?_⟩
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range (L+1), C * expTwo ((r+η)*n) * ((L:ℝ)+1)^k := by
      have := expTwo_pos ((r+η)*n)
      apply Finset.sum_le_sum
      intro j hj
      have le : (j:ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (u n j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_left le _) _) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem rectangle_sum_rate (hr : 0 ≤ r) (hf : HasRate f r) :
    HasRate (fun n L => ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (L+1), f i j) r :=
  rank_sum_rate hr (length_sum_rate hf)

/-- Re-encoding a journal at a different dynamic base. Each occurrence
pays the width of its original address and a base-dependent surcharge. -/
theorem logBits_copy_le (A B : ℕ) (xs : List ℕ) :
    logBits B xs ≤ logBits A xs + xs.length * (addressBits B + 1) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi : addressBits i ≤ addressBits (data A i) :=
      Nat.size_le_size (by unfold data; omega)
    have dest := Heap.data_bits_le B i
    simp only [logBits, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem logBits_copy_rate {A : Cost} {xs : ℕ → ℕ → List ℕ}
    (hb : HasRate B b) (hw : HasRate (fun n L => logBits (A n L) (xs n L)) r) :
    HasRate (fun n L => logBits (B n L) (xs n L)) r := by
  have hl : HasRate (fun n L => (xs n L).length) r :=
    hw.mono (fun _ _ => Heap.length_le_logBits ..)
  exact (hw.add (mul_zero_rate hl ((addressBits_rate hb).add constant_one))).mono
    (fun n L => logBits_copy_le (A n L) _ _)

/-- A common multiplier evaluated at an upper bound on the *sum* of
the capacities. The PC term is the absolute end of the guest text. -/
def multiplier (B pc size slots : ℕ) : ℕ :=
  1000000 * Clear.scale B slots (boundary pc size)

theorem multiplier_rate (hb : HasRate B b) (hp : HasRate pc p) (hf : HasRate f r)
    (size : ℕ) : HasRate (fun n L => multiplier (B n L) (pc n L) size (f n L)) 0 :=
  scale_rate _ (((constant_one.add (addressBits_rate hb)).add (addressBits_rate hf)).add
    (boundary_bits_rate hp size))

theorem callFee_le {a p₀ len T B pc size slots : ℕ} (hb : a ≤ B) (hp : p₀ ≤ pc)
    (hc : capacity len T ≤ slots) :
    callFee a p₀ size len T ≤ capacity len T * multiplier B pc size slots := by
  let m := capacity len T
  let w := Clear.scale B slots (boundary pc size)
  have ne : 1 ≤ m := by unfold m capacity; omega
  have le : len + 1 ≤ m := Nat.le_add_right ..
  have ht : T + 1 ≤ m := Nat.le_add_left ..
  have b₁ : addressBits a ≤ addressBits B := Nat.size_le_size hb
  have p₁ : addressBits (boundary p₀ size) ≤ addressBits (boundary pc size) :=
    Nat.size_le_size (Nat.add_le_add_right hp _)
  have m₁ : addressBits m ≤ addressBits slots := Nat.size_le_size hc
  have l₁ : addressBits len ≤ addressBits slots :=
    Nat.size_le_size ((Nat.le_succ _).trans (le.trans hc))
  have log : logBits a (List.range (len+1)) ≤ m * (2*w) :=
    (logBits_range_le ..).trans (Nat.mul_le_mul le (by unfold w Clear.scale; omega))
  have sim : price a p₀ size m ≤ 4096 * w := by
    unfold price w Clear.scale
    omega
  have work : 64 * T ≤ 64 * (m*w) :=
    Nat.mul_le_mul_left _ (((Nat.le_succ _).trans ht).trans
      (Nat.le_mul_of_pos_right _ (by unfold w Clear.scale; omega)))
  have charge : Invoke.allowance a p₀ size T (List.range (len+1)) ≤ 4162 * (m*w) := by
    rw [Invoke.allowance, List.length_range]
    have term := Nat.mul_le_mul ht sim
    rw [show m * (4096*w) = 4096 * (m*w) by ring] at term
    rw [show m * (2*w) = 2 * (m*w) by ring] at log
    change logBits a _ + 64*T + (T+1)*price a p₀ size m ≤ _
    omega
  have loop : (m+1) * Clear.scale a m (boundary p₀ size) ≤ 2 * (m*w) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by unfold w Clear.scale; omega)
  simp only [callFee, reserve, eraseBound, List.length_range, multiplier]
  change Invoke.allowance a p₀ size T (List.range (len+1)) +
    200 * ((m+1) * Clear.scale a m (boundary p₀ size) +
      Invoke.allowance a p₀ size T (List.range (len+1))) ≤ m * (1000000 * w)
  rw [show m * (1000000 * w) = 1000000 * (m*w) by ring]
  omega

/-- Uniform closure under the original sum of input sizes, time and one
header and observation per call. Individual placements and bases can vary. -/
theorem calls_sum_rate (I : ℕ → ℕ → Finset ι) (base pos len T : ℕ → ℕ → ι → ℕ)
    (G : Program) (hb : HasRate B b) (hp : HasRate pc p)
    (bases : ∀ n L, ∀ i ∈ I n L, base n L i ≤ B n L)
    (places : ∀ n L, ∀ i ∈ I n L, pos n L i ≤ pc n L)
    (hs : HasRate (fun n L => ∑ i ∈ I n L, capacity (len n L i) (T n L i)) r) :
    HasRate (fun n L => ∑ i ∈ I n L,
      callFee (base n L i) (pos n L i) G.length (len n L i) (T n L i)) r := by
  apply sum_overhead_rate I _ _ hs (multiplier_rate hb hp hs G.length)
  intro n L i hi
  exact callFee_le (bases n L i hi) (places n L i hi)
    (Finset.single_le_sum (f := fun j => capacity (len n L j) (T n L j))
      (fun _ _ => Nat.zero_le _) hi)

end CVPRelease.LinkRate
