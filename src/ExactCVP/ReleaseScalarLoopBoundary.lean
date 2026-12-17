import ExactCVP.ReleaseScalarLoopRuns

/-!
# Boundary cases on the actual tape and output registers

The failure condition is a disjunction. Different slots of the same
tape may fail for different reasons. A successful final slot and
exhaustion have identical cursor and count, but different status.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open IntegerSampler (ticket)

variable {W : Window} {m : Memory} {q c : ℚ} {w p src : ℕ} {hq : 0 < q}
  {x : Scalar.Tape (tapeSize q c p)} {i : Fin (attempts p)} {k : ℤ}

def proposal (x : Scalar.Tape (tapeSize q c p)) (i : Fin (attempts p)) : ℤ :=
  lo q c p + (pair x i).1.val

theorem slot_none_iff :
    slot x i = none ↔ count q c p ≤ (pair x i).1.val ∨
      ticket q c (h p) (proposal x i) ≤ (pair x i).2.val :=
  Roll.test_none_iff

theorem slot_some_iff :
    slot x i = some k ↔ (pair x i).1.val < count q c p ∧ k = proposal x i ∧
      (pair x i).2.val < ticket q c (h p) k :=
  Roll.test_some_iff

theorem invalid_index (bad : count q c p ≤ (pair x i).1.val) : slot x i = none :=
  slot_none_iff.mpr (.inl bad)

theorem at_threshold (eq : (pair x i).2.val = ticket q c (h p) (proposal x i)) :
    slot x i = none :=
  slot_none_iff.mpr (.inr eq.ge)

theorem zero_mass (zero : ticket q c (h p) (proposal x i) = 0) : slot x i = none :=
  slot_none_iff.mpr (.inr (zero.trans_le (Nat.zero_le _)))

theorem cutoff (large : Int.ofNat (h p) * ScalarBounds.exponentDen q c ≤
    ScalarBounds.exponentNum q c (proposal x i)) : slot x i = none :=
  Roll.cutoff large

/-- Exact identification of the successful slot, including every earlier failure. -/
theorem Result.status_one_iff (r : Result hq src x m) :
    m 242 = 1 ↔ ∃ i : Fin (attempts p), Rejected x i.val ∧ slot x i = some (m 244) ∧
      used m = i.val + 1 := by
  constructor
  · intro yes
    obtain ⟨a, stop, reg, _⟩ := r.stopping
    have hit {n : ℕ} {v : Option ℤ} (t : Stop x n v) (g : Registers c n 0 v m) :
        ∃ j : Fin (attempts p), Rejected x j.val ∧ slot x j = some (m 244) ∧ n = j.val + 1 := by
      cases t with
      | hit j z prev win =>
        have val : m 244 = z := g.scalar
        exact ⟨j, prev, by rw [val, win], rfl⟩
      | exhausted _ =>
        have no : m 242 = 0 := g.status
        omega
    exact hit stop reg
  · rintro ⟨j, prev, win, _⟩
    exact (r.success prev win).1

/-- Including equality, zero ticket, and arbitrary mixtures with invalid indices. -/
theorem exhaustion_runs (b : Bounds W q c w p src) (input : Input m q c p)
    (base : m 225 = (src : ℤ)) (tags : Pilot.B.Tagged m src (List.ofFn x))
    (fail : ∀ j, count q c p ≤ (pair x j).1.val ∨
      ticket q c (h p) (proposal x j) ≤ (pair x j).2.val) :
    Runs W text m (ticks q c w p) writes (fun u => Result b.positive src x u ∧
      u 242 = 0 ∧ u 244 = ScalarBounds.nearest c ∧ u 246 = (attempts p : ℤ) ∧
      u 225 = ((src + tapeSize q c p : ℕ) : ℤ)) :=
  (runs_of_bounds b input base tags).result fun _ _ r =>
    ⟨r, r.exhausted fun j => slot_none_iff.mpr (fail j)⟩

/-- A success ends the physical loop immediately, even when the suffix
contains many acceptable pairs. The budget stops at that slot. -/
theorem success_runs (b : Bounds W q c w p src) (input : Input m q c p)
    (base : m 225 = (src : ℤ)) (tags : Pilot.B.Tagged m src (List.ofFn x))
    (prev : Rejected x i.val) (win : slot x i = some k) :
    Runs W text m (ticksFor q c w p (i.val+1)) writes (fun u => Result b.positive src x u ∧
      u 242 = 1 ∧ u 243 = k ∧ u 244 = k ∧ u 246 = ((i.val+1 : ℕ) : ℤ) ∧
      u 225 = ((src + (i.val+1) * blockSize q c p : ℕ) : ℤ) ∧
      Words u (pair x i).1.val (pair x i).2.val) := by
  obtain ⟨v, n, path, acct, out, fr, wr⟩ := certificate b input base tags
  have bound := acct.actual
  rw [(out.at_stop (.hit i k prev win)).1] at bound
  exact ⟨v, n, path, bound, ⟨out, out.success prev win⟩, fr, wr⟩

end CVPRelease.ScalarLoop
