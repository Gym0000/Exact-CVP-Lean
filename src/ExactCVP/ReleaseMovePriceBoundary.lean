import ExactCVP.ReleaseMovePricePlaced

/-! # Interior guest clocks, empty shapes and failed rectangular replays -/

namespace CVPRelease.MovePrice

open Spec (Basis cvpBits svpBits)
open MatVec (Mat)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate Schedule Fits hot gamma alpha paper)
open InputBounds (W W_rate)
open LinkRate (const_rate)

variable {m n : ℕ}

/-- The maximum over lengths really occurs in the price, even if the
cost at the largest length happens to vanish. -/
theorem cap_le_cost (S : Program) (U : Cost) (B : Basis m n) (M : Mat m n) (e : ℤ)
    (P h pc o u : ℕ) :
    Rect.queryCap U n ((svpBits B).length + h) ≤ MoveOne.cost S U B M e P h pc o u := by
  unfold MoveOne.cost MoveOne.serviceCost IssuedClip.dispatchPrice
  refine le_trans ?_ (Nat.le_add_left ..)
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (Nat.le_add_left ..)
  unfold IssuedClip.allowance Issued.allowance
  dsimp only
  refine le_trans ?_ (Nat.le_add_right ..)
  exact (SvcRate.guest_le_price ..).trans (Nat.le_add_left ..)

namespace Boundary

def spike : Cost := fun _ l => if l = 3 then 999 else 0

theorem spike_rate : HasRate spike 0 :=
  (const_rate 999).mono fun _ _ => by unfold spike; split <;> decide

theorem interior (n K : ℕ) :
    spike n (SvcRate.queryWidth K) = 0 ∧ Rect.queryCap spike n K = 999 := by
  have len : 8 ≤ SvcRate.queryWidth K := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨ite_eq_right (by omega), le_antisymm ?_ ?_⟩
  · refine Finset.sup_le fun _ _ => ?_
    unfold spike
    split <;> decide
  · exact SvcRate.le_queryCap spike n (l := 3) (by omega)

/-- The interior peak survives in the actual charge and in the single
budget, at all placements, including distinct entry and reset PCs. -/
theorem nonmonotone {A : Basis m n} (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (x : Greedy.Tapes n) (S : Program) {F : Cost} (hf : HasRate F 0)
    (P o pc resetPC : ℕ) :
    let L := (cvpBits A t).length
    let B := (Greedy.replay A x n).basis
    let u := Moves.gridExponent B
    let h := Moves.height B u
    let M := GramRebase.matrix (GramRebase.current A t x n)
    let e : ℤ := Twice.inputDen A t
    let cost := MoveOne.cost S spike B M e P h pc o u
    P.size ≤ F n L → o.size ≤ F n L →
    HasRate (budget S spike F pc resetPC) 0 ∧
    spike n (SvcRate.queryWidth ((svpBits B).length + h)) = 0 ∧
    spike n (wire n L) = 0 ∧ 999 ≤ cost ∧
    cost + MoveOne.resetCost P h u e B resetPC ≤ budget S spike F pc resetPC n L := by
  intro L B u h M e cost hp ho
  have rate := budget_rate spike_rate hf S pc resetPC
  rw [max_self] at rate
  obtain ⟨small, eq⟩ := interior n ((svpBits B).length + h)
  exact ⟨rate, small, (interior n (parameter n L)).1,
    eq.ge.trans (cap_le_cost S spike B M e P h pc o u),
    (of_replay full t x n).one_le hp ho S spike pc resetPC⟩

/-- The rectangular reservation includes two 200-squared reply buffers.
At rank zero the scheduled movement count remains positive. -/
theorem empty (A : Basis 0 0) (t : Fin 0 → ℚ) (x : Greedy.Tapes 0)
    (c : Schedule) (S : Program) (U : Cost) :
    let B := (Greedy.replay A x 0).basis
    let M := GramRebase.matrix (GramRebase.current A t x 0)
    let e : ℤ := Twice.inputDen A t
    let u := Moves.gridExponent B
    let h := Moves.height B u
    (cvpBits A t).length = 4 ∧ h = 0 ∧ Moves.repetitions h (hot c 0) 4 = 1925185536 ∧
    MoveOne.increment h B = 80221 ∧
    MoveOne.cost S U B M e 258 h 0 258 u + MoveOne.resetCost 258 h u e B 19 ≤
      budget S U (fun _ _ => 9) 0 19 0 4 := by
  intro B M e u h
  have len := (InputBounds.Boundary.empty_shape A t).1
  have wireLen : (svpBits B).length = 4 := by simp [Wire.svpBits_length]
  have hh : h = 0 := by rw [show h = Moves.height B u from rfl, MoveCount.height_exact, zero_mul]
  have bill := (of_replay (A := A) linearIndependent_empty_type t x 0).one_le
    (F := fun _ _ => 9) (P := 258) (o := 258) (by decide) (by decide) S U 0 19
  rw [len] at bill
  refine ⟨len, hh, ?_, ?_, bill⟩
  · rw [hh, hot, Nat.zero_div]
    decide
  · rw [hh, MoveOne.increment, NetTape.length_zero, wireLen]
    decide

theorem zero_clock (ρ : ℝ) : HasRate (fun _ _ => 0) ρ := by
  refine ⟨0, fun η _ => ⟨1, one_pos, fun n L => ?_⟩⟩
  rw [Nat.cast_zero, Nat.cast_one, one_mul, pow_zero, mul_one]
  exact (CVP.Parameters.expTwo_pos _).le

/-- Exercise the negative-rate branch of the schedule margin. -/
theorem negative (S : Program) (pc resetPC : ℕ) :
    let U : Cost := fun _ _ => 0
    let F : Cost := fun _ L => W L
    HasRate (budget S U F pc resetPC) 0 ∧
      HasRate (growingBudget paper S U F pc resetPC) (1 - alpha paper) := by
  have fit : Fits paper (-1) (1/648) := by
    constructor <;> norm_num [paper, CVP.Parameters.theta, gamma]
  have single := budget_rate (zero_clock (-1)) W_rate S pc resetPC
  rw [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)] at single
  exact ⟨single, growingBudget_rate fit (zero_clock (-1)) W_rate S pc resetPC⟩

open SVPBoost.Boundary (matrix independent)
open Greedy.Boundary (reject)
open InputBounds.Boundary (outside)

/-- Every proposed pivot was rejected. The starting frontier is already
above two to the public polynomial, then advances by the full reservation
every time. The price covers the actual failed basis and exterior target. -/
theorem failed_growing (pc resetPC : ℕ) :
    let x : Greedy.Tapes 2 := fun _ => List.replicate (Driver.rounds 2) none
    let L := (cvpBits matrix outside).length
    let B := (Greedy.replay matrix x 2).basis
    let M := GramRebase.matrix (GramRebase.current matrix outside x 2)
    let e : ℤ := Twice.inputDen matrix outside
    let u := Moves.gridExponent B
    let h := Moves.height B u
    let k := Moves.repetitions h (hot paper 2) 4
    let U : Cost := fun _ _ => 1
    let F : Cost := fun _ l => W l + 1 + 2 + 1
    let o := 2 ^ W L
    let P := fun i => o + 2 + i * MoveOne.increment h B
    x ∈ (Greedy.history matrix (Driver.rounds 2) reject U 2).support ∧
    ¬ Projector.Ready B 2 ∧
    HasRate (growingBudget paper reject U F pc resetPC) (1 - alpha paper) ∧
    (P k).size ≤ grownBits paper F 2 L ∧
    (∑ i ∈ Finset.range k, (MoveOne.cost reject U B M e (P i) h pc o u +
      MoveOne.resetCost (P i) h u e B resetPC)) ≤ growingBudget paper reject U F pc resetPC 2 L := by
  intro x L B M e u h k U F o P
  have fit := CVP.Parameters.paper_fits
  have hf : HasRate F 0 := ((W_rate.add (const_rate 1)).add (const_rate 2)).add (const_rate 1)
  have hu : HasRate U (42/100) := (const_rate 1).raise (by norm_num)
  have start : o.size ≤ W L + 1 := Nat.size_pow.le
  have ho : o.size ≤ F 2 L := start.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hp : (P 0).size ≤ F 2 L := by
    rw [show P 0 = o + 2 by unfold P; rw [zero_mul, add_zero]]
    exact size_add_le start
  have step (i : ℕ) (_ : i < k) : P (i+1) ≤ MoveOne.limit (P i) h B := by
    rw [MoveOne.limit_eq]
    unfold P
    rw [Nat.succ_mul, ← Nat.add_assoc]
  have b := of_replay independent outside x 2
  refine ⟨InputBounds.history_iff.mpr ?_, BatchCharge.Boundary.fallback_failure _,
    growingBudget_rate fit hu hf reject pc resetPC,
    (b.growth (c := paper) P hp step le_rfl le_rfl).2,
    b.growing_total (c := paper) le_rfl P o hp ho step reject U pc resetPC⟩
  intro i
  refine ⟨List.length_replicate .., ?_⟩
  intro y hy
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
  rw [Greedy.decodedCall, Greedy.Boundary.reject_kernel _ (SVPBoost.remaining i.isLt),
    PMF.mem_support_pure_iff]

#print axioms cap_le_cost
#print axioms spike
#print axioms spike_rate
#print axioms interior
#print axioms nonmonotone
#print axioms empty
#print axioms zero_clock
#print axioms negative
#print axioms failed_growing

end Boundary
end CVPRelease.MovePrice
