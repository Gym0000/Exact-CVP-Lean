import ExactCVP.ReleaseGridArgsRead

/-!
# Interpretation of the returned arguments

These definitions describe the arguments and effects of the scheduled
calls. Both consume rows from one array. The only effects of a list
request are those of its forest. No movement service appears.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

variable {m n x y : ℕ} {A : Basis m n} {c : Schedule} {v : Memory} {us : List (Coeff n)}

section Calls
variable {M : Type → Type} [Monad M]

/-- Expose the actual forest count, depth, table parameter and movement rows. -/
def listCall (A : Basis m n) (t : Fin m → ℚ) (q δ : ℚ) (supply : RecPlan.SupplyBits M)
    (d a R : ℕ) (rows : List (Coeff n)) : M (List (Coeff n)) :=
  CleanList.programByIds A t q δ d a rows <$> GeneralForest.run supply d A t q a R 6

def directCall (A : Basis m n) (t : Fin m → ℚ) (supply : RecPlan.SupplyBits M)
    (v : ℕ → ℤ) (q : ℚ) : M (Coeff n) :=
  CleanList.choose A t <$> listCall A t q RationalChart.Exact.zero supply (v 121).toNat (v 124).toNat
    (v 126).toNat (coldRows n v)

def hotCall (A : Basis m n) (t : Fin m → ℚ) (supply : RecPlan.SupplyBits M)
    (v : ℕ → ℤ) (δ q : ℚ) : M (List (Coeff n)) :=
  listCall A t q δ supply (v 120).toNat (v 123).toNat (v 126).toNat (hotRows n v)

/-- One tag, then exactly two hot requests with the same tolerance. -/
def hotTrial (A : Basis m n) (t : Fin m → ℚ) (supply : RecPlan.SupplyBits M)
    (v : ℕ → ℤ) (search : Warm.Search n M) (δ q : ℚ) : M (Coeff n) :=
  supply n >>= fun w =>
    let Y := ActualTags.queries A t w
    hotCall A Y.1 supply v δ q >>= fun xs =>
    hotCall A Y.2 supply v δ q >>= fun ys => search w xs ys

def margin (v : ℕ → ℤ) (u : ℚ) :=
  RationalChart.Exact.mul (RationalChart.Exact.integer (v 122)) u

theorem Counters.margin (out : Counters c n (height A) v) (u : ℚ) :
    GridArgs.margin v u = ActualTags.tolerance c n u := by
  rw [GridArgs.margin, RationalChart.Exact.mul_eq, RationalChart.Exact.integer_eq,
    out.tags, Int.cast_natCast, ActualTags.tolerance_eq]

variable (t : Fin m → ℚ) (supply : RecPlan.SupplyBits M)

theorem Samples.direct_eq (samp : Samples A c us v) (out : Counters c n (height A) v) (q : ℚ) :
    directCall A t supply v q = GridSolve.direct A t supply c us q := by
  rw [directCall, out.lower, out.coldTable, out.forest, Int.toNat_natCast, Int.toNat_natCast,
    Int.toNat_natCast, (samp.both out).2]
  rfl

theorem Samples.hot_eq (samp : Samples A c us v) (out : Counters c n (height A) v) (u q : ℚ) :
    hotCall A t supply v (ActualTags.tolerance c n u) q = Warm.make A u q us supply c t := by
  rw [hotCall, out.upper, out.hotTable, out.forest, Int.toNat_natCast, Int.toNat_natCast,
    Int.toNat_natCast, (samp.both out).1]
  rfl

theorem Samples.trial_eq (samp : Samples A c us v) (out : Counters c n (height A) v)
    (search : Warm.Search n M) (u q : ℚ) :
    hotTrial A t supply v search (ActualTags.tolerance c n u) q =
      Warm.trial A t u q us supply c search := by
  have make (target : Fin m → ℚ) := samp.hot_eq target supply out u q
  simp only [hotTrial, make]
  rfl

/-- The three-instruction handoff can be used verbatim for both hot lists. -/
theorem Samples.handoff (samp : Samples A c us v) (out : Counters c n (height A) v)
    (tol : Tolerance c n x y v) (search : Warm.Search n M) (q : ℚ) :
    hotTrial A t supply v search (ratioAt v 134) q =
      Warm.trial A t ((x:ℚ)/y) q us supply c search := by
  rw [tol.value]
  exact samp.trial_eq t supply out search _ _

end Calls

def coldScales (A : Basis m n) (v : ℕ → ℤ) := GridSolve.positions A (v 121).toNat
def hotScales (A : Basis m n) (v : ℕ → ℤ) := GridSolve.positions A (v 120).toNat

noncomputable section

/-- The single pure zero competes after all direct positions and before
the first pair. Equal positions and repetitions retain their multiplicity. -/
def turns (A : Basis m n) (t : Fin m → ℚ) (v : ℕ → ℤ) (search : Warm.Search n PMF) :=
  FirstFold.pairPruned (directCall A t RecPlan.fair v)
    (fun u => hotTrial A t RecPlan.fair v search (margin v u))
    (coldScales A v) (hotScales A v) (v 125).toNat 0

variable (t : Fin m → ℚ) (search : Warm.Search n PMF)

theorem Samples.turns_eq (samp : Samples A c us v) (out : Counters c n (height A) v) :
    turns A t v search = GridOrder.turns A t c us search := by
  have coldLaw : directCall A t RecPlan.fair v = GridOrder.directLaw A t c us :=
    funext (samp.direct_eq t RecPlan.fair out)
  have hotLaw : (fun u => hotTrial A t RecPlan.fair v search (margin v u)) =
      GridOrder.trialLaw A t c us search := by
    funext u q
    rw [out.margin]
    exact samp.trial_eq t RecPlan.fair out search u q
  rw [turns, coldLaw, hotLaw, coldScales, hotScales, out.lower, out.upper, out.trials,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  rfl

/-- The register formula counts every trial and exactly one deterministic
fallback, also when a list of positions is empty. -/
theorem Counters.shape (out : Counters c n (height A) v) (us : List (Coeff n)) :
    (GridOrder.turns A t c us search).length =
      (coldScales A v).length + (1 + (coldScales A v).length *
        ((hotScales A v).length * (v 125).toNat)) := by
  rw [GridOrder.shape, coldScales, hotScales, out.lower, out.upper, out.trials,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

theorem Samples.order (samp : Samples A c us v) (out : Counters c n (height A) v) :
    GridSolve.walk A t RecPlan.fair c us search =
      (FirstFold.seqP (turns A t v search)).map (CleanList.choose A t) := by
  rw [samp.turns_eq t search out, GridOrder.order]

end

#print axioms directCall
#print axioms hotCall
#print axioms hotTrial
#print axioms margin
#print axioms coldScales
#print axioms hotScales
#print axioms Samples.direct_eq
#print axioms Samples.hot_eq
#print axioms Samples.trial_eq
#print axioms Samples.handoff
#print axioms Samples.turns_eq
#print axioms Counters.shape
#print axioms Samples.order

end CVPRelease.GridArgs
