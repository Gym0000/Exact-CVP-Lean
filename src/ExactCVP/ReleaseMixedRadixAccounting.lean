import ExactCVP.ReleaseMixedRadixBudget

/-!
# Partial scans, preparation visits and exact loop counts

A partial scan retains an actual record from the processed interval. Thus
the operand bounds of one visit suffice for every incumbent. The preparation
counts below refer to arithmetic rows and cells, assuming the shared
Gram–Schmidt data. List representation costs are outside these counts.
-/

namespace CVPRelease.MixedRadix

open Spec
open Tiny (Table leafCount)
open ScalarBounds (bits)

variable {m n L W H : ℕ} (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)

theorem scan_record (r i j : ℕ) (hj : j < i) :
    ∃ u < i+r, scan A t g (scale A t) r i (record A t g (scale A t) j) =
      record A t g (scale A t) u := by
  induction r generalizing i j with
  | zero => exact ⟨j,hj,rfl⟩
  | succ r ih =>
    rw [scan, show i + r.succ = i + 1 + r by omega]
    split
    · exact ih (i+1) i (by omega)
    · exact ih (i+1) j (by omega)

/-- Start with code zero, then compare codes 1 through r inclusive. -/
def through (w : Weights) (P : Prepared m n) (r : ℕ) : Winner n × ℕ :=
  let p := visit w P 0
  online w P r 1 p.1 p.2

theorem through_eq (w : Weights) (r : ℕ) :
    ∃ u ≤ r, through w (prepare A t g) r =
      (record A t g (scale A t) u, (r+1)*candidateWork w m n + r*w.comparison) := by
  obtain ⟨u,hu,h⟩ := scan_record A t g r 1 0 (by decide)
  refine ⟨u,by omega,?_⟩
  rw [through, visit_eq, online_eq, Nat.succ_mul, Nat.add_comm (r * candidateWork w m n)]
  exact Prod.ext h rfl

/-- Weights give each count separately. No second decoding pass is needed. -/
theorem scan_counts (w : Weights) :
    let N := leafCount n
    (exhaustive w (prepare A t g)).2 =
      N*w.candidate + N*n*w.digit + N*n*n*w.centerCell + N*m*w.scoreRow +
        N*m*n*w.scoreCell + (N-1)*w.comparison := by
  rw [exhaustive_eq]
  dsimp only [scanWork,candidateWork,digitWork,rowWork]
  ring

theorem counter_size (hm : m ≤ L) (n : ℕ) :
    (scanWork units m n).size + 1 ≤ wireWidth n L := by
  have h : scanWork units m n ≤ leafCount n * ((n+L+2)*(n+1)) := by
    apply (scanWork_mono units hm n).trans
    rw [scanWork_eq]
    have hle : 1 + n*(1+n) + L*(1+n) + 1 ≤ (n+L+2)*(n+1) := by nlinarith
    have hmul := Nat.mul_le_mul_left (leafCount n) hle
    rw [Nat.mul_add _ _ 1, Nat.mul_one] at hmul
    omega
  have hs (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsize := (Nat.size_le_size h).trans
    (ScalarBounds.size_mul (count_size n) (ScalarBounds.size_mul (hs _) (hs _)))
  have hc : codeBits n ≤ 1 + n*(n+2) := by unfold codeBits; gcongr; omega
  refine (Nat.add_le_add_right hsize 1).trans ?_
  apply (Nat.add_le_add_right (Nat.add_le_add_right hc _) _).trans
  simp only [wireWidth, Nat.pow_eq]
  ring_nf
  omega

variable {A t g}

/-- At every stopping point the retained vector and score obey the same
bounds as the fresh candidate, and the unit-visit counter fits as well. -/
theorem incumbent_bounds (hf : Fields A t g H)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hm : m ≤ L) {r : ℕ} (hr : r < leafCount n) :
    let p := through units (prepare A t g) r
    p.1.index ≤ r ∧ p.1.index.size ≤ codeBits n ∧
      Bounded p.1.vector (pathBits n H) ∧
      p.1.value.natAbs.size ≤ scoreBits m n W (pathBits n H) ∧
      p.2 ≤ scanWork units m n ∧ p.2.size + 1 ≤ wireWidth n L := by
  obtain ⟨u,hu,he⟩ := through_eq A t g units r
  have hb := decode_bounded hf (hu.trans_lt hr)
  have hle : (r+1)*candidateWork units m n + r*units.comparison ≤ scanWork units m n := by
    unfold scanWork
    gcongr <;> omega
  rw [he]
  exact ⟨hu,(Nat.size_le_size (hu.trans hr.le)).trans (count_size n),hb,
    (score_bounds ha ht hb).final,hle,(Nat.add_le_add_right (Nat.size_le_size hle) 1).trans
      (counter_size hm n)⟩

/-- Computing each prefix product independently takes i multiplications
for divisor i and n more for the exclusive limit. -/
theorem radix_work (n : ℕ) : n + ∑ i : Fin n, i.val ≤ n*n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin n => 1+i.val)
    (g := fun _ => n) fun i _ => by have := i.isLt; omega
  simpa [Finset.sum_add_distrib] using h

/-- Count the target dot pair and only the strict upper triangle used for
the column dot pairs. Each pair includes one division. -/
def fieldWork (m n : ℕ) : ℕ :=
  (List.ofFn fun i : Fin n =>
    (2*m+1) + (List.ofFn fun j : Fin n => if i < j then 2*m+1 else 0).foldr (· + ·) 0).foldr
      (· + ·) 0

theorem fieldWork_le (m n : ℕ) : fieldWork m n ≤ n*(n+1)*(2*m+1) := by
  simp only [fieldWork, ← List.sum_eq_foldr, List.sum_ofFn]
  calc
    _ ≤ ∑ _i : Fin n, ((2*m+1) + ∑ _j : Fin n, (2*m+1)) := by
      refine Finset.sum_le_sum fun i _ => Nat.add_le_add_left (Finset.sum_le_sum ?_) _
      intro j _
      split <;> omega
    _ = _ := by simp; ring

/-- Count the input cells, radix products, coordinate preparation, two
passes per cleared array, all online visits and the final square transport. -/
def visits (m n : ℕ) :=
  (n + (List.ofFn fun i : Fin n => i.val).foldr (· + ·) 0) +
    (m*(n+1) + fieldWork m n + 2*n*(n+1) + 2*m*(n+1) + n*n) + scanWork units m n

theorem visits_le (hm : m ≤ L) (n : ℕ) : visits m n ≤ totalWork n L := by
  refine le_trans ?_ (work_le hm n)
  rw [visits, ← List.sum_eq_foldr, List.sum_ofFn, setupWork]
  exact Nat.add_le_add_right (Nat.add_le_add (radix_work n)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (fieldWork_le m n) _) _) _) _)) _

theorem visits_rate {c : CVP.Parameters.Schedule} {ρ δ : ℝ} (hc : CVP.Parameters.Fits c ρ δ)
    {M : CVP.Parameters.Cost} (hm : ∀ n l, Regime.main c n = false → M n l ≤ l) :
    CVP.Parameters.HasRate (restricted c (fun n l => visits (M n l) n)) 0 :=
  ZeroRate.mono (c := c) (g := totalWork) (total_rate hc)
    (fun n l h => visits_le (hm n l h) n)

#print axioms through
#print axioms fieldWork
#print axioms visits
#print axioms scan_record
#print axioms through_eq
#print axioms counter_size
#print axioms radix_work
#print axioms fieldWork_le
#print axioms scan_counts
#print axioms incumbent_bounds
#print axioms visits_le
#print axioms visits_rate

end CVPRelease.MixedRadix
