import ExactCVP.ReleaseRectWidth
import ExactCVP.ReleaseRectLaw

/-!
# Uniform bounds for the standalone calls

The common size parameter for an entire trial is the length of the input
basis plus the exponent `H`. The rate is evaluated at the original column
count. The cap takes a finite maximum, since the public cost function need
not be monotone. These are charges of the solver itself, excluding caller work.
-/

namespace CVPRelease.Rect

open GDD.External GDD.External.SD16 CVP.Parameters
open LinftySVP.Algorithm (Program State)

variable {m n p H : ℕ} (A : Spec.Basis m n)
  {z : GFH.Residues n p} {D : Forced.IntMatrix n} {Q : Spec.Basis m n}

/-- A per-modulus bound on the bit length of the exact transmitted matrix. -/
theorem query_length [NeZero p] (hD : kernelChange z = some D) :
    (Spec.svpBits (computeQuery A D)).length ≤ (Spec.svpBits A).length +
      m * n * (4 * (Spec.svpBits A).length + 2 * p.size + 8) := by
  let w := 4 * (Spec.svpBits A).length + 2 * p.size + 8
  have hentry (i : Fin m) (j : Fin n) : Wire.fractionLength (computeQuery A D i j) ≤ w := by
    have hw := query_entry_width A hD i j
    rw [Wire.fractionLength_eq]
    unfold w
    omega
  rw [Wire.svpBits_length (computeQuery A D)]
  apply Nat.add_le_add
  · rw [Wire.svpBits_length]
    exact Nat.le_add_right ..
  · refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j).trans_eq ?_
    simp [w, Nat.mul_assoc]

/-- Every valid modulus word, including the uppermost offset and all composites,
fits in this many bits. -/
theorem candidate_width {i : ℕ} (hi : i ≤ H + 16) (t : Fin (2 ^ i)) :
    (Range.candidate i t).size ≤ H + 17 := by
  have ht := (Finset.mem_Ico.mp (Range.candidate_mem i t)).2
  rw [← pow_succ'] at ht
  exact (Nat.size_le.mpr ht).trans (by omega)

/-- One polynomial bound covers the entire trial, regardless of the residue. -/
theorem prepare_length [NeZero p] (hp : p.size ≤ H + 17) (h : prepare A z = some (D, Q)) :
    (Spec.svpBits Q).length ≤ 8 * ((Spec.svpBits A).length + H + 1) ^ 2 := by
  obtain ⟨_, hD, rfl⟩ := (prepare_some_iff A).mp h
  let K := (Spec.svpBits A).length + H
  have hl : (Spec.svpBits A).length ≤ K := Nat.le_add_right ..
  calc
    _ ≤ _ := query_length A hD
    _ ≤ K + m * n * (6 * (K + 7)) := by gcongr; omega
    _ = K + m * n * 6 * (K + 7) := by rw [Nat.mul_assoc (m * n)]
    _ ≤ K + K * (K + 7) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ ((entry_count_le A).trans hl)) _
    _ ≤ 8 * (K + 1) ^ 2 := by nlinarith

/-- Analytical maximum of the original budget over all possible query lengths. -/
noncomputable def queryCap (T : Cost) : Cost :=
  fun r K => (Finset.range (8 * (K + 1) ^ 2 + 1)).sup (T r)

theorem cost_le_queryCap (T : Cost) [NeZero p] (hp : p.size ≤ H + 17)
    (h : prepare A z = some (D, Q)) :
    T n (Spec.svpBits Q).length ≤ queryCap T n ((Spec.svpBits A).length + H) :=
  Finset.le_sup (f := T n) (Finset.mem_range.mpr (Nat.lt_succ_of_le (prepare_length A hp h)))

/-- A quadratic input expansion preserves the exponent in rank and at most
doubles the degree fixed before the rate slack is chosen. -/
theorem queryCap_rate {T : Cost} {ρ : ℝ} (ht : HasRate T ρ) : HasRate (queryCap T) ρ := by
  obtain ⟨k, hk⟩ := ht
  refine ⟨2 * k, fun η hη => ?_⟩
  obtain ⟨C, hC, hcost⟩ := hk η hη
  refine ⟨C * 9 ^ k, by positivity, fun r K => ?_⟩
  have hne : (Finset.range (8 * (K + 1) ^ 2 + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨l, hl, he⟩ := Finset.exists_mem_eq_sup _ hne (T r)
  rw [queryCap, he]
  have hb : (l : ℝ) + 1 ≤ 9 * ((K : ℝ) + 1) ^ 2 := by
    have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hpos : 0 < (K + 1) ^ 2 := by positivity
    have h : l + 1 ≤ 9 * (K + 1) ^ 2 := by omega
    exact_mod_cast h
  have hexp := expTwo_pos ((ρ + η) * r)
  refine (hcost r l).trans ?_
  calc
    _ ≤ (C : ℝ) * expTwo ((ρ + η) * r) * (9 * ((K : ℝ) + 1) ^ 2) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb k) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

variable {S : Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col)

/-- The same rate witness controls every request of every input shape. -/
theorem solver_cap_rate : HasRate (queryCap (cost hS)) ρ := queryCap_rate (cost_rate hS)

include hA in
/-- All supported executions obey both charges. This estimate uses the actual
observation fuel and a uniform cap independent of the point of interest. -/
theorem issued_resources [NeZero p] (hp : p.size ≤ H + 17) (h : prepare A z = some (D, Q))
    (s : State) (hs : s ∈ (states S (cost hS) Q).support) :
    s.halted = true ∧ s.time ≤ queryCap (cost hS) n ((Spec.svpBits A).length + H) ∧
      s.peak ≤ queryCap (cost hS) n ((Spec.svpBits A).length + H) := by
  have hle := cost_le_queryCap A (cost hS) hp h
  obtain ⟨hh, ht, hpeak⟩ := (accepted_call A hS hA h).2 s hs
  exact ⟨hh, ht.trans hle, hpeak.trans hle⟩

include hA in
/-- Specialization to the actual first bin and offset, without a width premise. -/
theorem sampled_resources {u : ℕ} (hu : u ≤ H) (t : Fin (2 ^ (u + 16)))
    {w : GFH.Residues n (Range.candidate (u + 16) t)} (h : prepare A w = some (D, Q))
    (s : State) (hs : s ∈ (states S (cost hS) Q).support) :
    s.halted = true ∧ s.time ≤ queryCap (cost hS) n ((Spec.svpBits A).length + H) ∧
      s.peak ≤ queryCap (cost hS) n ((Spec.svpBits A).length + H) := by
  let : NeZero (Range.candidate (u + 16) t) := ⟨(Mixture.candidate_pos _ t).ne'⟩
  exact issued_resources A hS hA (candidate_width (Nat.add_le_add_right hu 16) t) h s hs

end CVPRelease.Rect
