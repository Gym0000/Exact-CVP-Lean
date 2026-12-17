import ExactCVP.ReleaseInputBoundsPrefix
import ExactCVP.ReleaseInputBoundsPlaced

/-! # Endpoint tests with actual laws and public encodings -/

namespace CVPRelease.InputBounds.Boundary

open Spec (Basis Coeff answer cvpBits svpBits)
open CVPBase
open LinftySVP.Algorithm (Program execute)
open CVP.Parameters (Cost)
open ActualTags (queries)
open SVPBoost.Boundary (matrix independent)
open Greedy.Boundary (reject)
open RationalChart (projectOff)

/-- Rank zero still has a grid position and two ambient targets. -/
theorem rank_zero {m : ℕ} (B : Basis m 0) (t : Fin m → ℚ) (S : Program) (U : Cost) :
    Bounds B t S U (Tiny.start B) (cvpBits B t).length ∧
    wireQuota B (fun _ => []) = 0 ∧ (GridSolve.widths B).length = 1 ∧
    ∀ w : Fin 0 → Bool, queries B t w = (t, 0) := by
  have hs : Tiny.start B ∈ (Greedy.law B (Driver.rounds 0) S U).support := by
    rw [Greedy.law_empty, PMF.mem_support_pure_iff]
  refine ⟨of_support linearIndependent_empty_type t hs, ?_, ?_, ?_⟩
  · simp [wireQuota_eq]
  · rw [GridSolve.widths, List.length_map, Grid.squares_length, Grid.matrixGrid_length]
    simp
  · intro w
    apply Prod.ext
    · funext i
      simp [(WarmTargets.queries_row B t w i).1, WarmTargets.selected_zero]
    · funext i
      simp [(WarmTargets.queries_row B t w i).2, WarmTargets.selected_zero]

theorem empty_shape (B : Basis 0 0) (t : Fin 0 → ℚ) :
    (cvpBits B t).length = 4 ∧ GridSolve.widths B = [1/4] ∧
    (GridSolve.positions B 0).length = 1 ∧ (GridSolve.positions B 1).length = 0 := by
  have eq : GridSolve.widths B = [1/4] := by
    have he : Grid.entryBits B = 0 := rfl
    rw [GridSolve.widths, Grid.matrixGrid, he]
    decide +kernel
  refine ⟨?_, eq, ?_, ?_⟩
  · rw [Wire.cvpBits_zero_rows_length]
    decide
  · simp [GridSolve.positions, eq, GridSolve.allowed]
  · simp [GridSolve.positions, eq, GridSolve.allowed]

/-- Negative nonintegral third coordinate, perpendicular to both columns. -/
def outside : Fin 3 → ℚ :=
  fun i => if i.val = 2 then ⟨-7, 3, by decide, by decide⟩ else RationalChart.Exact.zero

theorem outside_span : outside ∉ rationalSpan (columnLattice matrix) := by
  intro mem
  have zero := (ProjectionBits.full_cut matrix outside).2.mpr mem
  exact (by decide : projectOff matrix 2 outside 2 ≠ 0) (congrFun zero 2)

/-- A real rejecting guest forces fallback, violates readiness and retains
the nonzero full residual on the left for every tape. -/
theorem failed_rectangular :
    ∃ s ∈ (Greedy.law matrix (Driver.rounds 2) reject (fun _ _ => 1)).support,
      ¬ Projector.Ready s.basis 2 ∧
      Bounds matrix outside reject (fun _ _ => 1) s (cvpBits matrix outside).length ∧
      ∀ w, projectOff s.basis 2 (queries s.basis outside w).1 ≠ 0 ∧
        projectOff s.basis 2 (queries s.basis outside w).2 = 0 := by
  obtain ⟨s, hs⟩ := (Greedy.law matrix (Driver.rounds 2) reject (fun _ _ => 1)).support_nonempty
  have bad := (PMF.toOuterMeasure_apply_eq_one_iff ..).mp
    (Greedy.Boundary.failure_mass (Driver.rounds 2)) hs
  have h := of_support independent outside hs
  refine ⟨s, hs, bad.2, h, fun w => ?_⟩
  obtain ⟨_, right, iff, _⟩ := h.toBeforeTables.full_cut w
  exact ⟨fun zero => outside_span (iff.mp zero), right⟩

/-- A large decodable answer that loses even against a unit column. -/
def loser : Coeff 2 := fun _ => 37

theorem loser_wire : (answer loser).length = 29 := by
  rw [Wire.answer_length, Fin.sum_univ_two]
  decide

/-- The writer guest returns a losing tuple on every first-batch call.
The prefix extends to a genuine complete path, so the losing proposal is
charged even though it never becomes the selected pivot. -/
theorem losing_reply :
    ∃ (G : Program) (U : Cost) (x : Greedy.Tapes 2),
      x ∈ (Greedy.history matrix (Driver.rounds 2) G U 2).support ∧
      some loser ∈ x 0 ∧ Greedy.winner matrix x 0 ≠ loser ∧
      (answer loser).length ≤ W (cvpBits matrix outside).length ∧
      (∑ i, (x i).length) = 10 := by
  let ws := Decode.Boundary.tagged (answer loser)
  let G := Decode.Boundary.guest ws
  obtain ⟨a, _, writes⟩ := Decode.Boundary.writer_trial (svpBits matrix) ws
  let U : Cost := fun _ _ => a
  have fit : (answer loser).length ≤ ShortBits.cap (svpBits matrix).length := by
    rw [loser_wire]
    exact (by decide : 29 ≤ ShortBits.cap (4 * 2 + 4)).trans
      (ShortBits.cap_mono (ShortBits.rank_cost matrix independent))
  obtain ⟨cpu, mem⟩ := (execute G (svpBits matrix) (a+1)).support_nonempty
  have yes : some loser ∈ (Greedy.decodedCall G U 2 matrix).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨cpu, mem,
      Decode.reply_answer (by decide) (Decode.Boundary.stored (writes cpu mem)) fit⟩
  let empty : Greedy.Tapes 2 := fun _ => []
  let batch := List.replicate (Driver.rounds 2) (some loser)
  have query (x : Greedy.Tapes 2) : Greedy.query matrix x 0 = matrix :=
    Projector.image_zero matrix
  have first : Greedy.record empty 0 batch ∈
      (Greedy.history matrix (Driver.rounds 2) G U 1).support := by
    change _ ∈ (Greedy.history matrix (Driver.rounds 2) G U ((0 : Fin 2).val+1)).support
    rw [Greedy.history_succ matrix (0 : Fin 2), PMF.mem_support_bind_iff]
    refine ⟨empty, (PMF.mem_support_pure_iff ..).mpr rfl,
      (PMF.mem_support_map_iff ..).mpr ⟨batch, ?_, rfl⟩⟩
    rw [query]
    apply (SVPBoost.tapes_support _).mpr
    refine ⟨List.length_replicate .., ?_⟩
    intro y hy
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
    exact yes
  obtain ⟨x, hx, eq⟩ := (extension_iff (by decide : 1 ≤ 2)).mp first
  have head := congrFun eq (0 : Fin 2)
  rw [Greedy.record, Function.update_self, takeBatches, ite_eq_left (by decide)] at head
  have listed : some loser ∈ x 0 := by
    rw [← head]
    exact List.mem_replicate.mpr ⟨by decide, rfl⟩
  have hist := (input independent outside).history hx
  refine ⟨G, U, x, history_iff.mpr hx, listed, ?_, (hist.replies 0 loser listed).1, hist.count⟩
  intro win
  have bound := (Greedy.winner_safe matrix x 0 independent).2
  rw [query, win] at bound
  exact (by rw [SVPBoost.Boundary.distance]; decide +kernel : ¬ Distance.squared matrix 0 loser ≤ Projector.squares matrix 0) bound

/-- Decreasing either argument can raise a clock. The rectangle bound
still pays for its interior peak. -/
def spike (r l : ℕ) : ℕ := if r = 1 ∧ l = 3 then 999 else 0

theorem nonmonotone (L : ℕ) :
    spike 2 3 = 0 ∧ spike 1 4 = 0 ∧ spike 1 3 = 999 ∧ 999 ≤ clock spike 2 L := by
  have hl := (le_base L).trans (base_le_W L)
  exact ⟨rfl, rfl, rfl, clock_le spike (r := 1) (l := 3) (by decide) (by omega)⟩

open Decode.Boundary (guest tagged host bank dst out start)

/-- The first matrix request at a nonzero PC. One signed zero is written,
then the rank check rejects the tuple. The second cell keeps its old value. -/
theorem wrong_rank (dirty : ℕ → ℤ) :
    let bs := svpBits matrix
    let ws := tagged [true, false, false]
    ∃ a μ y, Decode.Run (host ws) (guest ws) (bank bs) 258 (out bs) (dst bs) 2
        (start bs dirty) bs a μ ∧ y ∈ μ.support ∧
      DecoderExit (host ws) (start bs dirty) (bank bs) (out bs) (dst bs)
        matrix (cvpBits matrix outside).length
        (Decode.price (bank bs) 258 3 (guest ws).length bs.length a) y ∧
      y.state.mem 11 = 1 ∧ y.state.mem 2 = 0 ∧ y.state.mem (dst bs) = 0 ∧
      y.state.mem (dst bs + 1) = (start bs dirty).mem (dst bs + 1) := by
  intro bs ws
  have len : 2 ≤ bs.length := le_trans (by decide : 2 ≤ 4*2+4)
    (ShortBits.rank_cost matrix independent)
  have cap : 4 ≤ ShortBits.cap bs.length :=
    (by decide : 4 ≤ ShortBits.cap 2).trans (ShortBits.cap_mono len)
  obtain ⟨y, run⟩ := Decode.Boundary.execute_case len ws dirty
  obtain ⟨a, μ, exec, hy⟩ := run.law
  have fr : Parse.Framing [false, false] [⟨[], false⟩] [] := ⟨rfl, Or.inl rfl⟩
  have res := run.framed (by change 3 ≤ ShortBits.cap bs.length; omega) fr
  have count : y.state.mem 11 = 1 := res.parsed.count
  have first := ((input independent outside).step (fun _ => []) 0).request
  have query : Greedy.query matrix (fun _ => []) 0 = matrix := Projector.image_zero matrix
  rw [query] at first
  have word := (res.parsed.field 0 (by decide)).1
  rw [Nat.add_zero] at word
  exact ⟨a, μ, y, exec, hy, first.exit exec le_rfl hy, count, res.flag,
    word, (exec.saved hy).2.2 1
      (by rw [count]; decide) (by omega)⟩

#print axioms outside
#print axioms loser
#print axioms spike
#print axioms rank_zero
#print axioms empty_shape
#print axioms outside_span
#print axioms failed_rectangular
#print axioms loser_wire
#print axioms losing_reply
#print axioms nonmonotone
#print axioms wrong_rank

end CVPRelease.InputBounds.Boundary
