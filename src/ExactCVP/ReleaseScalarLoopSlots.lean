import ExactCVP.ReleaseScalarLoopText

/-! # Logical slots, stopping rule and exact cost of an attempted prefix -/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)

variable {q c : ℚ} {p : ℕ}

/-- A slot is indexed from zero. The counter in the output is one-based
on a hit and equals the attempt limit on exhaustion. -/
def pair (x : Scalar.Tape (tapeSize q c p)) (i : Fin (attempts p)) :
    Scalar.Roll (indexSize q c p) (h p) :=
  Scalar.unpack (indexSize q c p) (h p) (Scalar.chunk x i)

def slot (x : Scalar.Tape (tapeSize q c p)) (i : Fin (attempts p)) : Option ℤ :=
  SamplingABI.test q c p (pair x i).1.val (pair x i).2.val

def Rejected (x : Scalar.Tape (tapeSize q c p)) (d : ℕ) : Prop :=
  ∀ i : Fin (attempts p), i.val < d → slot x i = none

/-- The status is determined even when both paths give the same integer. -/
inductive Stop (x : Scalar.Tape (tapeSize q c p)) : ℕ → Option ℤ → Prop where
  | hit (i : Fin (attempts p)) (k : ℤ) (earlier : Rejected x i.val)
      (accept : slot x i = some k) : Stop x (i.val + 1) (some k)
  | exhausted (all : ∀ i, slot x i = none) : Stop x (attempts p) none

variable {x : Scalar.Tape (tapeSize q c p)} {d l u : ℕ} {a : Option ℤ}

theorem Rejected.succ {hd : d < attempts p} (prev : Rejected x d)
    (fail : slot x ⟨d, hd⟩ = none) : Rejected x (d+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
  · exact prev i lt
  · rw [show i = ⟨d, hd⟩ from Fin.ext eq]
    exact fail

theorem Stop.bounds (s : Stop x u a) : 0 < u ∧ u ≤ attempts p := by
  cases s with
  | hit i _ _ _ => exact ⟨Nat.succ_pos _, i.isLt⟩
  | exhausted _ => exact ⟨ScalarBounds.attempts_pos p, le_rfl⟩

theorem Stop.unique {v : ℕ} {b : Option ℤ} (s : Stop x u a) (t : Stop x v b) :
    u = v ∧ a = b := by
  cases s with
  | hit i k early win =>
    cases t with
    | hit j z prior ok =>
      rcases lt_trichotomy i.val j.val with lt | eq | gt
      · rw [prior i lt] at win
        contradiction
      · obtain rfl := Fin.ext eq
        exact ⟨rfl, win.symm.trans ok⟩
      · rw [early j gt] at ok
        contradiction
    | exhausted all =>
      rw [all i] at win
      contradiction
  | exhausted all =>
    cases t with
    | hit i k early win =>
      rw [all i] at win
      contradiction
    | exhausted _ => exact ⟨rfl, rfl⟩

/-- Return of the plan, with the tape cast only along the ABI length identity. -/
theorem plan_scan (hq : 0 < q) (x : Scalar.Tape (tapeSize q c p)) :
    (IntegerSampler.plan q c (1 / 2 ^ p)).run (Scalar.reindex (tape_eq hq c p) x) =
      Scalar.scanFrom (slot x) (ScalarBounds.nearest c) (attempts p) 0 (by omega) := by
  rw [Roll.plan_run hq]
  exact (Scalar.scan_eq_firstAccepted (Scalar.unpack (indexSize q c p) (h p))
    (fun r => SamplingABI.test q c p r.1.val r.2.val) (ScalarBounds.nearest c) (attempts p) x).symm

/-- Body cost excludes the outer guard and the back edge. -/
def bodySteps (x : Scalar.Tape (tapeSize q c p)) (i : Fin (attempts p)) : ℕ :=
  (Roll.ticks (blockSize q c p) + Attempt.steps q c p (pair x i).1.val (pair x i).2.val) +
    (3 + 3)

/-- Exact accumulated clocks through the last back edge, excluding setup.
Values outside the reserved tape are never used in the machine theorem. -/
def elapsed (x : Scalar.Tape (tapeSize q c p)) : ℕ → ℕ
  | 0 => 0
  | d+1 => elapsed x d + if hd : d < attempts p then bodySteps x ⟨d, hd⟩ + 3 else 0

theorem elapsed_zero (x : Scalar.Tape (tapeSize q c p)) : elapsed x 0 = 0 := rfl

theorem elapsed_succ (x : Scalar.Tape (tapeSize q c p)) (hd : d < attempts p) :
    elapsed x (d+1) = elapsed x d + (bodySteps x ⟨d, hd⟩ + 3) := by
  rw [elapsed, dite_eq_left hd]

theorem elapsed_sum (x : Scalar.Tape (tapeSize q c p)) (d : ℕ) :
    elapsed x d = ∑ j ∈ Finset.range d,
      if hj : j < attempts p then bodySteps x ⟨j, hj⟩ + 3 else 0 := by
  induction d with
  | zero => simp [elapsed_zero]
  | succ d ih => rw [elapsed, Finset.sum_range_succ, ih]

theorem elapsed_le (hp : 1 ≤ p) (x : Scalar.Tape (tapeSize q c p)) (hd : d ≤ attempts p) :
    elapsed x d ≤ d * (bodyTicks q c p + 3) := by
  induction d with
  | zero => simp only [elapsed_zero, zero_mul, le_refl]
  | succ d ih =>
    rw [elapsed_succ x hd, Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
      (Attempt.steps_le _ _ hp _ _)) le_rfl) le_rfl

end CVPRelease.ScalarLoop
