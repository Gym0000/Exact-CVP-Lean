import ExactCVP.ReleaseScalarScan

/-! # Indexed rejection with a fixed number of bits per attempt -/

namespace CVPRelease.Scalar
open GDD.Sampling

/-- Numerical inputs to the reader. `value` is random access to the window and
`numerator` is evaluated only for valid candidates. -/
structure Params where
  limit : ℕ
  h : ℕ
  count : ℕ
  value : ℕ → ℤ
  mode : ℤ
  numerator : ℤ → ℕ

namespace Params

def indexBits (p : Params) : ℕ := Nat.clog 2 p.count

def bits (p : Params) : ℕ := p.limit * (p.indexBits + p.h)

/-- Strict tests on both words. An out-of-range index consumes its slot. -/
def attempt (p : Params) (u : Roll p.indexBits p.h) : Option ℤ :=
  if u.1.val < p.count then
    let k := p.value u.1.val
    if u.2.val < p.numerator k then some k else none
  else none

def run (p : Params) (x : Tape p.bits) : ℕ × ℤ :=
  scan (fun t => p.attempt (unpack p.indexBits p.h t)) p.mode p.limit x

def sample (p : Params) (x : Tape p.bits) : ℤ := (p.run x).2

theorem run_eq (p : Params) (x : Tape p.bits) :
    p.run x = firstAccepted p.attempt p.mode (blocks (unpack p.indexBits p.h) p.limit x) :=
  scan_eq_firstAccepted _ _ _ _ _

/-- The counter is part of the pushforward, so no success is conditioned upon. -/
theorem run_law (p : Params) :
    (Draw.uniform (Tape p.bits)).map p.run =
      (GDD.Prob.iidList (scalarAttemptRoll p.indexBits p.h) p.limit).map
        (firstAccepted p.attempt p.mode) := by
  rw [← rolls_law, PMF.map_comp]
  exact congrArg (fun f => (Draw.uniform (Tape p.bits)).map f) (funext p.run_eq)

/-- With the GDD parameters the reader uses exactly `scalarAttemptBits`, including
its index rejection and the strict dyadic comparison. No coin range condition is needed. -/
theorem scalar_law (d : ScalarDomain) (q δ : ℚ) (h : ℕ) (a : ℤ → ℕ) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let p : Params := ⟨scalarBudgetJ T, h, scalarWindowCount d b T,
      scalarWindowValue d b T, d.mode, a⟩
    (Draw.uniform (Tape p.bits)).map p.sample = scalarSampler d q δ h a := by
  dsimp only
  rw [scalarSampler_eq_firstAccepted]
  let b := scalarCeilWidth q
  let T := scalarBudgetT δ
  let p : Params := ⟨scalarBudgetJ T, h, scalarWindowCount d b T,
    scalarWindowValue d b T, d.mode, a⟩
  change (Draw.uniform (Tape p.bits)).map (Prod.snd ∘ p.run) = _
  rw [← PMF.map_comp, run_law, PMF.map_comp]
  rfl

theorem invalid (p : Params) (u : Roll p.indexBits p.h) (hi : p.count ≤ u.1.val) :
    p.attempt u = none := by
  simp [attempt, Nat.not_lt.mpr hi]

theorem accepted_iff (p : Params) (u : Roll p.indexBits p.h) (k : ℤ) :
    p.attempt u = some k ↔ u.1.val < p.count ∧ k = p.value u.1.val ∧ u.2.val < p.numerator k := by
  unfold attempt
  split
  · dsimp only
    split <;> simp_all [eq_comm]
  · simp_all

theorem rejected_iff (p : Params) (u : Roll p.indexBits p.h) :
    p.attempt u = none ↔
      p.count ≤ u.1.val ∨ p.numerator (p.value u.1.val) ≤ u.2.val := by
  unfold attempt
  split
  · dsimp only
    split <;> simp_all
  · simp_all

end Params
end CVPRelease.Scalar
