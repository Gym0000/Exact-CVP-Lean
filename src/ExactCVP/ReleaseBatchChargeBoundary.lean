import ExactCVP.ReleaseBatchChargeFailure

/-! # Empty rank, losing answers, nonmonotone clocks and large addresses -/

namespace CVPRelease.BatchCharge.Boundary

open Spec (Basis cvpBits svpBits)
open CVP.Parameters (Cost HasRate)
open LinftySVP.Algorithm (Program)
open SVPBoost.Boundary (matrix independent)
open InputBounds.Boundary (outside loser)
open InputBounds (W clock)
open Greedy.Boundary (reject)

/-- The driver's repetition count is positive even when the set of
proper cuts is empty. No prologue or test is charged in that case. -/
theorem rank_zero {m : ℕ} (B : Basis m 0) (t : Fin m → ℚ) (S : Program)
    (U F P I : Cost) (x : Greedy.Tapes 0) (f p pc : Fin 0 → ℕ) :
    x ∈ (Greedy.history B (Driver.rounds 0) S U 0).support ∧
    totalTicks B x U = 0 ∧ pathTotal B x S U f p pc = 0 ∧
    totalPrice B x S U f p pc = 0 ∧ budget S U F P I 0 (cvpBits B t).length = 0 := by
  refine ⟨InputBounds.history_iff.mpr (fun i => Fin.elim0 i), ?_⟩
  simp only [totalTicks_eq, pathTotal_eq, totalPrice_eq, Finset.univ_eq_empty,
    Finset.sum_empty, budget, Nat.zero_mul, and_self]

/-- The accepted tuple (37,37) is larger than the incumbent. Its writer
still incurs the full payload allowance at its recorded position. -/
theorem losing_answer (F P I : Cost) :
    let L := (cvpBits matrix outside).length
    ∃ (S : Program) (U : Cost) (x : Greedy.Tapes 2),
      x ∈ (Greedy.history matrix (Driver.rounds 2) S U 2).support ∧
      Greedy.winner matrix x 0 ≠ loser ∧
      (∃ j : Fin (x 0).length, (x 0).get j = some loser ∧
        ShotStore.replyWidth (ShortBits.cap (svpBits (Greedy.query matrix x 0)).length)
          ((x 0).get j) = ShortBits.cap (svpBits (Greedy.query matrix x 0)).length / 2) ∧
      ∀ f p pc : Fin 2 → ℕ, (∀ i, f i ≤ F 2 L) → (∀ i, p i ≤ P 2 L) → (∀ i, pc i ≤ I 2 L) →
        totalTicks matrix x U ≤ pathTotal matrix x S U f p pc ∧
        pathTotal matrix x S U f p pc ≤ totalPrice matrix x S U f p pc ∧
        totalPrice matrix x S U f p pc ≤ budget S U F P I 2 L := by
  obtain ⟨S, U, x, hx, mem, lost, _, _⟩ := InputBounds.Boundary.losing_reply
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp mem
  have path := InputBounds.history_bounds independent outside hx
  refine ⟨S, U, x, hx, lost, ⟨j, hj, ?_⟩, fun f p pc hf hp hi =>
    ⟨ticks_le_pathTotal path f p pc, pathTotal_le path f p pc, total_le path f p pc hf hp hi⟩⟩
  rw [hj]
  rfl

/-- Exponential in the public length polynomial. The width has rate zero. -/
def far : Cost := fun _ L => Nat.pow 2 (W L)

theorem far_bits : SvcRate.SmallBits far := by
  apply (InputBounds.W_rate.add CVP.Parameters.constant_one).mono
  intro _ L
  exact (Nat.size_pow (n := W L)).le

/-- Increasing either argument at the rank-one request can lose the
entire guest allowance. -/
def dropClock (L : ℕ) : Cost :=
  fun r l => if r = 1 ∧ l < W L then 97 else 0

theorem drop_rate (L : ℕ) : HasRate (dropClock L) 0 :=
  (LinkRate.const_rate 97).mono fun _ _ => by unfold dropClock; split <;> omega

theorem lower_wire {l L : ℕ} (h : l ≤ InputBounds.base L ^ 8) : l < W L := by
  have twice := InputBounds.power_le_W (a := 8) (k := 2) L (by decide) (by decide)
  have pos := Nat.pow_pos (InputBounds.base_pos L) (n := 8)
  omega

/-- The costly point is an actual adaptive query on a supported history.
All three placements vary. Only their address widths enter the rate. -/
theorem nonmonotone (t : Fin 3 → ℚ) :
    let L := (cvpBits matrix t).length
    let U := dropClock L
    let F : Cost := fun n l => far n l + 2
    let P : Cost := fun _ _ => 514
    let I : Cost := fun _ _ => 5
    let f := fun i : Fin 2 => far 2 L + i.val
    let p := fun i : Fin 2 => 512 + i.val
    let pc := fun i : Fin 2 => 3 + i.val
    HasRate (budget reject U F P I) 0 ∧
    ∃ x ∈ (Greedy.history matrix (Driver.rounds 2) reject U 2).support,
      let l := (svpBits (Greedy.query matrix x 1)).length
      U 1 l = 97 ∧ U 2 l = 0 ∧ U 1 (W L) = 0 ∧ 97 ≤ clock U 2 L ∧
      totalTicks matrix x U ≤ totalPrice matrix x reject U f p pc ∧
      totalPrice matrix x reject U f p pc ≤ budget reject U F P I 2 L := by
  intro L U F P I f p pc
  obtain ⟨x, hx⟩ := (Greedy.history matrix (Driver.rounds 2) reject U 2).support_nonempty
  have path := InputBounds.history_bounds independent t hx
  have wire := lower_wire (path.steps 1).request.wire
  have cost : U 1 (svpBits (Greedy.query matrix x 1)).length = 97 :=
    ite_eq_left ⟨rfl, wire⟩
  refine ⟨budget_rate le_rfl (drop_rate L) (far_bits.shift 2)
    (LinkRate.addressBits_rate (LinkRate.const_rate 514))
    (LinkRate.addressBits_rate (LinkRate.const_rate 5)) reject, x, hx, cost, ?_, ?_, ?_, ?_⟩
  · exact ite_eq_right (fun h => (by decide : (2 : ℕ) ≠ 1) h.1)
  · exact ite_eq_right (fun h => (lt_irrefl _ h.2))
  · exact cost.ge.trans (InputBounds.clock_le U (by decide : 1 ≤ 2) wire.le)
  · exact history_support independent t hx f p pc
      (fun i => Nat.add_le_add_left i.isLt.le _)
      (fun i => Nat.add_le_add_left i.isLt.le 512)
      (fun i => Nat.add_le_add_left i.isLt.le 3)

#print axioms rank_zero
#print axioms losing_answer
#print axioms far
#print axioms far_bits
#print axioms dropClock
#print axioms drop_rate
#print axioms lower_wire
#print axioms nonmonotone

end CVPRelease.BatchCharge.Boundary
