import ExactCVP.ReleaseMoveOne
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseGramEnvelope
import ExactCVP.ReleaseMoveCount
import ExactCVP.ReleaseBatchCharge

/-!
# Movement data on the original CVP wire

The integer table is the transpose of the columns obtained using the original
denominator. All bounds below hold for arbitrary greedy tapes at every cut.
-/

namespace CVPRelease.MovePrice

open Spec (Basis cvpBits svpBits)
open MatVec (Mat)
open LinftySVP.Algorithm (bits)
open CVP.Parameters (Cost HasRate)
open InputBounds (W W_rate)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate length_rate)

variable {m n h u L P : ℕ} {A B : Basis m n} {M : Mat m n} {e : ℤ}

/-- The data needed to price a call. No caller address is part of this record. -/
structure Bounds (B : Basis m n) (M : Mat m n) (e : ℤ) (h u L : ℕ) : Prop where
  rows : m ≤ L
  cols : n ≤ L
  basis : (svpBits B).length ≤ W L
  den : bits e ≤ L
  table : QueryRAM.tableBits M ≤ GramRebase.stageWidth L
  height : h ≤ W L
  radius : u ≤ W L
  tape : NetTape.length n h ≤ W L
  repetitions : ∀ d, Moves.repetitions h d 4 ≤ W L * 2^(132*d)

theorem tableBits_le (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (x : Greedy.Tapes n) (j : ℕ) :
    QueryRAM.tableBits (GramRebase.matrix (GramRebase.current A t x j)) ≤
      GramRebase.stageWidth (cvpBits A t).length := by
  have data := GramRebase.stage_small t x full j
  exact Finset.sup_le fun r _ => Finset.sup_le fun i _ => data.1 i r

/-- Neither support nor success of the optional replies is required. -/
theorem of_replay (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (x : Greedy.Tapes n) (j : ℕ) :
    let B := (Greedy.replay A x j).basis
    let u := Moves.gridExponent B
    Bounds B (GramRebase.matrix (GramRebase.current A t x j)) (Twice.inputDen A t)
      (Moves.height B u) u (cvpBits A t).length := by
  have input := InputBounds.input full t
  have state := input.state x j
  have mv := input.movement state
  exact ⟨input.rows, input.cols, state.basisLength, (CacheRAM.wire_den A t).2,
    tableBits_le full t x j, mv.height, mv.radius, mv.tape, mv.repetitions⟩

/-- Both summands of the rectangular query parameter vary with the replay. -/
def parameter : Cost := fun _ L => W L + W L

def wire : Cost := fun n L => SvcRate.queryWidth (parameter n L)

theorem parameter_rate : HasRate parameter 0 := W_rate.add W_rate

theorem wire_rate : HasRate wire 0 := SvcRate.queryWidth_rate parameter_rate

theorem Bounds.parameter_le (b : Bounds B M e h u L) :
    (svpBits B).length + h ≤ parameter n L :=
  Nat.add_le_add b.basis b.height

theorem Bounds.wire_le (b : Bounds B M e h u L) :
    SvcRate.queryWidth ((svpBits B).length + h) ≤ wire n L := by
  unfold wire SvcRate.queryWidth
  have := b.parameter_le
  gcongr

/-- The extra cells include the tape, plan, query and both reply buffers. -/
def incrementBudget : Cost := fun n L =>
  W L + n + n*n + L + (2 + 2*(L*n)) + 2 + wire n L + 2*(wire n L * wire n L)

theorem incrementBudget_rate : HasRate incrementBudget 0 := by
  have cells := (const_rate 2).add (scale_rate 2 (mul_zero_rate length_rate rank_rate))
  have before := (((W_rate.add rank_rate).add (mul_zero_rate rank_rate rank_rate)).add
    length_rate).add cells
  exact ((before.add (const_rate 2)).add wire_rate).add
    (scale_rate 2 (mul_zero_rate wire_rate wire_rate))

theorem Bounds.increment_le (b : Bounds B M e h u L) :
    MoveOne.increment h B ≤ incrementBudget n L := by
  have := b.tape
  have := b.rows
  have := b.wire_le
  unfold MoveOne.increment incrementBudget
  dsimp only
  gcongr

theorem Bounds.limit_le (b : Bounds B M e h u L) (P : ℕ) :
    MoveOne.limit P h B ≤ P + incrementBudget n L := by
  rw [MoveOne.limit_eq]
  exact Nat.add_le_add_left b.increment_le _

/-- The pre-dispatch and final frontiers share a single address bound. -/
theorem Bounds.bank_le (b : Bounds B M e h u L) (P : ℕ) :
    MoveOne.p P m n h ≤ P + incrementBudget n L :=
  (MoveOne.bank_le P h B).trans (b.limit_le P)

theorem size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_add_le {a b d : ℕ} (h : a.size ≤ d) :
    (a+b).size ≤ d + b + 1 :=
  (ClipRAM.sum_width a b).trans (Nat.add_le_add_right (Nat.add_le_add h (size_le_self _)) _)

#print axioms tableBits_le
#print axioms of_replay
#print axioms parameter_rate
#print axioms wire_rate
#print axioms Bounds.parameter_le
#print axioms Bounds.wire_le
#print axioms incrementBudget
#print axioms incrementBudget_rate
#print axioms Bounds.increment_le
#print axioms Bounds.limit_le
#print axioms Bounds.bank_le
#print axioms size_le_self
#print axioms size_add_le

end CVPRelease.MovePrice
