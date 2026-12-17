import ExactCVP.ReleaseScaledWeightsReader

/-! # The same resident multiplier throughout greedy replay -/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (bits State Program)
open LinftySVP.Algorithm.Structured (At)
open GramCore (Data Column)
open Spec (Basis Coeff)
open WeightJoin (program Execution precision)
open Greedy (replay Tapes)

variable {m d r k n p : ℕ} {X : Data m (15*d+r)} {y : Column m} {D : ℤ}
    {B : Basis m (15*d+r)} {t : Fin m → ℚ} {xs : List (Coeff (15*d+r-k))}
    {Q : ℚ} {P : Program} {s : State}

/-- Apply the producer after any number of greedy updates, for any answer
history. No shortestness, success event or new denominator is required. -/
theorem greedy_placed (rep : GramRebase.Represents X y D B t)
    (full : LinearIndependent ℚ B.col) (history : Tapes (15*d+r)) (stage : ℕ)
    (hk : k ≤ 15*d+r) (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (entry : Input p (GramRebase.multiply X (replay B history stage).change) y D k
      xs Q (precision xs.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let A := (replay B history stage).basis
    let U := GramRebase.multiply X (replay B history stage).change
    let g := GramActual.field m (15*d+r) (basisBits U y)
    let w := g + WeightJoin.tableBits xs.get
    let e := g + bits D
    let f := ScalarBounds.ratBits Q
    let b := precision xs.length n
    ∃ z j, Execution P s z j p m (15*d+r-k) xs.length w e f b
      (Output p U y D A t k xs ne Q n) (Input p U y D k xs Q b) := by
  intro A U g w e f b
  have good := Greedy.replay_represents B history full stage
  exact placed (rep.stage _ good) good.independent hk ne hq high (basis_small U y) le_rfl
    (WeightJoin.table_bound _ le_rfl) le_rfl entry live code

#print axioms greedy_placed

end CVPRelease.ScaledWeights
