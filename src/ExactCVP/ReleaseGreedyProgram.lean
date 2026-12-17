import ExactCVP.ReleaseFlagStep
import ExactCVP.ReleasePivot
import ExactCVP.ReleaseSVPBoost

/-!
# Greedy reduction with a monadic rectangular solver

Only the calls are effects. Each batch is collected in call order, including
rejections. Its winner changes the unprojected suffix, then a descending
size pass updates the entire basis and its accumulated coefficient map.
-/

namespace CVPRelease.Greedy

open Spec (Basis Coeff svpBits)
open CVPBase (LLLState)
open SVPBoost (Tape)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost)

variable {M : Type → Type} [Monad M] {m n r : ℕ}

/-- Keep the incumbent on equal scores, also during the initial column scan. -/
def tie : SVPBoost.Tie r := fun _ _ => false

/-- Perform the same action afresh at each draw. The first result heads the tape. -/
def draw (action : M (Option (Coeff r))) : ℕ → M (Tape r)
  | 0 => pure []
  | k+1 => action >>= fun x => List.cons x <$> draw action k

/-- One deterministic transition, including the size pass on a complete miss. -/
def advance (s : LLLState m n) (i : Fin n) (xs : Tape (n - i.val)) : LLLState m n :=
  let z := SVPBoost.select (Projector.image s.basis i.val) (SVPBoost.remaining i.isLt) tie xs
  FlagStep.accumulate s i (Pivot.pivot z)

/-- Execute the first columns in increasing order. Beyond the rank the state is final. -/
def through (A : Basis m n) (k : ℕ)
    (call : ∀ r : ℕ, Basis m r → M (Option (Coeff r))) : ℕ → M (LLLState m n)
  | 0 => pure (Tiny.start A)
  | j+1 =>
    let earlier := through A k call j
    if h : j < n then
      earlier >>= fun s =>
        advance s ⟨j, h⟩ <$> draw (call (n-j) (Projector.image s.basis j)) k
    else earlier

/-- The executable reference algorithm. No rank test or correctness proof is an input. -/
def program {M : Type → Type} [Monad M] {m n : ℕ} (A : Spec.Basis m n) (k : ℕ)
    (call : ∀ r : ℕ, Spec.Basis m r → M (Option (Spec.Coeff r))) :
    M (CVPBase.LLLState m n) :=
  through A k call n

theorem program_empty (A : Basis m 0) (k : ℕ)
    (call : ∀ r : ℕ, Basis m r → M (Option (Coeff r))) :
    program A k call = pure (Tiny.start A) := rfl

theorem advance_eq (s : LLLState m n) (i : Fin n) (xs : Tape (n-i.val)) :
    advance s i xs =
      FlagStep.accumulate s i (Pivot.pivot (SVPBoost.greedy s.basis i tie xs)) := rfl

noncomputable section

/-- Interpret a single call by the clipped decoder at the actual encoded length. -/
def decodedCall (S : Program) (T : Cost) (r : ℕ) (Q : Basis m r) : PMF (Option (Coeff r)) :=
  Decode.kernel S (svpBits Q) (T r (svpBits Q).length) r

/-- The law of the first `j` transitions, before the possible call at index `j`. -/
def prefixLaw (A : Basis m n) (k : ℕ) (S : Program) (T : Cost) (j : ℕ) :=
  through A k (decodedCall S T) j

/-- Distribution of the program's returned state, with no success conditioning. -/
def law (A : Basis m n) (k : ℕ) (S : Program) (T : Cost) : PMF (LLLState m n) :=
  program A k (decodedCall S T)

/-- Fresh independent draws at a single fixed query. -/
def batch (S : Program) (T : Cost) (k : ℕ) (Q : Basis m r) :=
  SVPBoost.tapes S Q (T r (svpBits Q).length) k

variable (A : Basis m n) (k : ℕ) (S : Program) (T : Cost)

theorem draw_eq_batch (Q : Basis m r) :
    draw (decodedCall S T r Q) k = batch S T k Q := by
  unfold batch
  induction k with
  | zero => exact SVPBoost.tapes_zero.symm
  | succ k ih =>
    rw [draw, ih, SVPBoost.tapes_succ]
    rfl

/-- In particular, this is a product on ordered lists with exactly `k` entries. -/
theorem batch_mass (Q : Basis m r) (xs : Tape r) :
    batch S T k Q xs =
      if xs.length = k then (xs.map (decodedCall S T r Q)).prod else 0 :=
  SVPBoost.tapes_mass xs

theorem prefixLaw_zero : prefixLaw A k S T 0 = PMF.pure (Tiny.start A) := rfl

/-- Conditional on the preceding state, use the projection of that very state. -/
theorem prefixLaw_succ (i : Fin n) :
    prefixLaw A k S T (i.val + 1) = (prefixLaw A k S T i.val).bind fun s =>
      (batch S T k (Projector.image s.basis i.val)).map (advance s i) := by
  unfold prefixLaw
  rw [through, dite_eq_left i.isLt]
  simp only [draw_eq_batch]
  rfl

theorem law_eq_prefixLaw : law A k S T = prefixLaw A k S T n := rfl

theorem law_empty (B : Basis m 0) : law B k S T = PMF.pure (Tiny.start B) := rfl

/-- Exact reachability, with both the previous state and the ordered replies retained. -/
theorem mem_prefixLaw_succ (i : Fin n) (t : LLLState m n) :
    t ∈ (prefixLaw A k S T (i.val + 1)).support ↔
      ∃ s ∈ (prefixLaw A k S T i.val).support,
      ∃ xs ∈ (batch S T k (Projector.image s.basis i.val)).support, advance s i xs = t := by
  simp only [prefixLaw_succ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]

/-- Finiteness uses only the cap on the decoder, even for an arbitrary guest. -/
theorem prefixLaw_finite {j : ℕ} (hj : j ≤ n) : (prefixLaw A k S T j).support.Finite := by
  induction j with
  | zero => rw [prefixLaw_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    rw [prefixLaw_succ A k S T i]
    apply SVPBoost.finite_bind _ _ (ih (Nat.le_of_lt hj))
    intro s _
    rw [PMF.support_map]
    exact (SVPBoost.tapes_finite _ _ _ _ (SVPBoost.remaining i.isLt)).image _

theorem law_finite : (law A k S T).support.Finite :=
  prefixLaw_finite A k S T le_rfl

end

#print axioms tie
#print axioms draw
#print axioms advance
#print axioms through
#print axioms program
#print axioms program_empty
#print axioms advance_eq
#print axioms decodedCall
#print axioms prefixLaw
#print axioms law
#print axioms batch
#print axioms draw_eq_batch
#print axioms batch_mass
#print axioms prefixLaw_zero
#print axioms prefixLaw_succ
#print axioms law_eq_prefixLaw
#print axioms law_empty
#print axioms mem_prefixLaw_succ
#print axioms prefixLaw_finite
#print axioms law_finite

end CVPRelease.Greedy
