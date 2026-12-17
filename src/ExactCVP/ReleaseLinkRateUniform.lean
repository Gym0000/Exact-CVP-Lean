import ExactCVP.ReleaseLinkRatePlaced

/-!
# Uniform bounds for complete calls

Input length and running time may have different exponents. The original
rank and length always index the costs, also for an input manufactured by
the caller. The program cannot inspect these mathematical bounds.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm Guest Simulation CVPRelease.Flow

variable {B pc len T : Cost} {r b p l : ℝ}

/-- Exact sum of the invocation allowance and the cleanup budget of a
path-dependent journal. No pointwise bound on its individual addresses. -/
theorem allowance_budget_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len r) (ht : HasRate T r) (G : Program) (ys : ℕ → ℕ → List ℕ)
    (count : ∀ n L, (ys n L).length ≤ capacity (len n L) (T n L))
    (width : ∀ n L, logBits (B n L) (ys n L) ≤
      Invoke.allowance (B n L) (pc n L) G.length (T n L) (List.range (len n L+1))) :
    HasRate (fun n L => Invoke.allowance (B n L) (pc n L) G.length (T n L)
        (List.range (len n L+1)) +
      Clear.budget (B n L) (boundary (pc n L) G.length) (ys n L)) r := by
  refine (callFee_rate hr hb hp hl ht G).mono fun n L => ?_
  simp only [callFee, reserve, List.length_range]
  exact Nat.add_le_add_left (budget_le _ _ (count n L) (width n L)) _

/-- Selecting one supported return at each pair of sizes never increases
the rate. Both the exact erase bill and the full budget are covered.
There is no regularity requirement on the selection or on the guest words. -/
theorem returned_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len r) (ht : HasRate T r) (G : Program) (ys : ℕ → ℕ → List ℕ)
    (path : ∀ n L, ∃ (H : Program) (s : State) (x : List Bool) (total : Memory → Prop)
        (μ : PMF (Exit Mark)) (y : Exit Mark),
      Invoke.Contract H G (B n L) (pc n L) s x (List.range (len n L + 1)) (T n L) total μ ∧
      y ∈ μ.support ∧ ys n L = y.value.journal) :
    HasRate (fun n L => Invoke.allowance (B n L) (pc n L) G.length (T n L)
        (List.range (len n L+1)) +
      Clear.budget (B n L) (boundary (pc n L) G.length) (ys n L)) r ∧
    HasRate (fun n L => Clear.bill (B n L) (ys n L).length (boundary (pc n L) G.length)
      (Clear.dest (B n L) (ys n L))) r := by
  have h := allowance_budget_rate hr hb hp hl ht G ys
    (fun n L => by
      obtain ⟨_,_,_,_,_,y,c,hy,eq⟩ := path n L
      obtain ⟨_,_,_,_,_,_,_,_,_,count,_⟩ := c.returned y hy
      rw [eq, capacity]
      rwa [List.length_range] at count)
    (fun n L => by
      obtain ⟨_,_,_,_,_,_,c,hy,eq⟩ := path n L
      rw [eq]
      exact (returned_costs c hy).2.1)
  exact ⟨h,h.mono (fun _ _ => (Clear.bill_budget ..).trans (Nat.le_add_left ..))⟩

/-- The same sum bound covers the actual copy loop, including its PC,
even if the number of calls itself has positive exponential rate. -/
theorem totalFee_sum_rate {ι : Type*} (I : ℕ → ℕ → Finset ι)
    (base pos length time : ℕ → ℕ → ι → ℕ) (G : Program)
    (hb : HasRate B b) (hp : HasRate pc p)
    (bases : ∀ n L, ∀ i ∈ I n L, base n L i ≤ B n L)
    (places : ∀ n L, ∀ i ∈ I n L, pos n L i ≤ pc n L)
    (hs : HasRate (fun n L => ∑ i ∈ I n L, capacity (length n L i) (time n L i)) r) :
    HasRate (fun n L => ∑ i ∈ I n L,
      totalFee (base n L i) (pos n L i) G.length (length n L i) (time n L i)) r := by
  have hp' : HasRate (fun n L => pc n L + 12) (max p 0) :=
    (hp.raise (le_max_left ..)).add ((const_rate _).raise (le_max_right ..))
  have calls := calls_sum_rate I base (fun n L i => pos n L i + 12) length time G
    hb hp' bases (fun n L i hi => Nat.add_le_add_right (places n L i hi) _) hs
  have factor := scale_rate 300 (((constant_one.add (addressBits_rate hb)).add
    (addressBits_rate hs)).add (addressBits_rate hp))
  simp only [totalFee, Finset.sum_add_distrib]
  refine HasRate.add ?_ calls
  apply sum_overhead_rate I _ _ hs factor
  intro n L i hi
  have size : length n L i + 1 ≤ capacity (length n L i) (time n L i) := Nat.le_add_right ..
  have range := size.trans (Finset.single_le_sum
    (f := fun j => capacity (length n L j) (time n L j)) (fun _ _ => Nat.zero_le _) hi)
  exact Nat.mul_le_mul size (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
      (Nat.size_le_size (bases n L i hi)) _) (Nat.size_le_size range))
        (Nat.size_le_size (places n L i hi))))

/-- Uniform prepared-entry theorem. The same bound is valid for every
input within the size cap, every host context and every supported result. -/
theorem uniform_call (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len l) (le : l ≤ r) (ht : HasRate T r) (G : Program) :
    ∃ fee : Cost, HasRate fee r ∧
      ∀ (n L : ℕ) (H : Program) (s : State) (x : List Bool) (t : ℕ)
        (total correct : Memory → Prop), x.length ≤ len n L → t ≤ T n L →
        Placed H (pc n L) (callCode (pc n L) G) →
        Invoke.Entry (B n L) (pc n L) s x (List.range (x.length+1)) →
        Spec.Trial G x t total correct →
        ∃ ν, Outcome H G (B n L) (boundary (pc n L) G.length) s x t (fee n L)
          total correct ν := by
  refine ⟨_, callFee_rate hr hb hp (hl.raise le) ht G, ?_⟩
  intro n L H s x t total correct size time pl entry sol
  obtain ⟨ν,done⟩ := call_placed pl entry sol
  exact ⟨ν, done.mono (callFee_mono _ _ _ size time)⟩

/-- Uniform execution including the input copy. The source location is
quantified *after* the fee and can vary freely inside the caller frame. -/
theorem uniform_program (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len l) (le : l ≤ r) (ht : HasRate T r) (G : Program) :
    ∃ fee : Cost, HasRate fee r ∧
      ∀ (n L : ℕ) (H : Program) (s : State) (x : List Bool) (src t : ℕ)
        (total correct : Memory → Prop), x.length ≤ len n L → t ≤ T n L →
        Placed H (pc n L) (program (pc n L) G) →
        CopyInv (B n L) src x 0 (x.length+1) s.mem →
        WellFormed s → s.halted = false → s.pc = pc n L →
        Spec.Trial G x t total correct →
        ∃ ν, Outcome H G (B n L) (boundary (pc n L+12) G.length) s x t (fee n L)
          total correct ν := by
  refine ⟨_, totalFee_rate hr hb hp (hl.raise le) ht G, ?_⟩
  intro n L H s x src t total correct size time pl init well live start sol
  obtain ⟨ν,done⟩ := program_run pl init well live start sol
  exact ⟨ν, done.mono (totalFee_mono _ _ _ size time)⟩

/-- A fixed placement needs no additional rate hypothesis. Twice the
fee pays the growth of both counters and the required observation fuel.
The degree is chosen before the desired strictly smaller saving. -/
theorem fixed_saving (hr : 0 ≤ r) (save : r < 1) (hb : HasRate B b)
    (hl : HasRate len l) (le : l ≤ r) (ht : HasRate T r) (pc : ℕ) (G : Program) :
    ∃ k : ℕ, ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℕ, 0 < C ∧ ∀ n L,
      ((2 * totalFee (B n L) pc G.length (len n L) (T n L) : ℕ) : ℝ) ≤
        C * expTwo ((1 - θ*(1-r))*n) * ((L:ℝ)+1)^k := by
  obtain ⟨k,h⟩ := scale_rate 2 (totalFee_rate hr hb (const_rate pc) (hl.raise le) ht G)
  refine ⟨k,fun θ _ hθ => ?_⟩
  have hτ : r < 1 - θ*(1-r) := by nlinarith
  obtain ⟨C,pos,bound⟩ := h (1 - θ*(1-r) - r) (sub_pos.mpr hτ)
  rw [add_sub_cancel] at bound
  exact ⟨C,pos,bound⟩

end CVPRelease.LinkRate
