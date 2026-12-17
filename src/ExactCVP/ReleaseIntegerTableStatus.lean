import ExactCVP.ReleaseIntegerTableBuild

/-!
# Status of the bounded ticket scan

The flag reports exhaustion independently of the value returned. In
particular a successful ticket can give the very same payload as a timeout.
-/

namespace CVPRelease.IntegerTable

open Suffix (Table lookup total Tape attempt draw drawIndex fairTape fallbackProb actual)
open GDD.Prob

variable {N r : ℕ} {P : Type*}

section Status

variable (t : Table N) (fallback : Fin N) (f : Fin N → P)

/-- Decode a single scan result. The first component is true on exhaustion. -/
def decodeStatus : Option (Fin (total t)) → Bool × P
  | none => (true, f fallback)
  | some k => (false, f (Weights.Pure.ticket (lookup t) k))

/-- A diagnostic version of the reader which runs the bounded scan once. -/
def drawStatus (x : Tape t r) : Bool × P :=
  decodeStatus t fallback f (attempt t x)

theorem drawStatus_eq (x : Tape t r) :
    drawStatus t fallback f x = ((attempt t x).isNone, draw t fallback f x) := by
  rw [drawStatus, Suffix.draw_eq]
  cases attempt t x <;> rfl

theorem status_iff (x : Tape t r) :
    (drawStatus t fallback f x).1 = true ↔
      ∀ j : Fin r, total t ≤ Weights.Pure.word (Weights.blocks x j) := by
  rw [drawStatus_eq]
  simp only [Option.isNone_iff_eq_none, attempt, Weights.Pure.firstAccepted_eq,
    Weights.firstAccepted_none_iff, Weights.Pure.word_eq]

theorem drawStatus_fallback (x : Tape t r) (ht : (drawStatus t fallback f x).1 = true) :
    drawStatus t fallback f x = (true, f fallback) := by
  rw [drawStatus_eq, Option.isNone_iff_eq_none] at ht
  rw [drawStatus, ht, decodeStatus]

/-- Every success identifies its first valid block and the half-open interval
of the selected index. A zero entry cannot be selected this way. -/
theorem drawStatus_success (x : Tape t r) (ht : (drawStatus t fallback f x).1 = false) :
    let i := drawIndex t fallback x
    ∃ j : Fin r,
      let k := Weights.Pure.word (Weights.blocks x j)
      (∀ l, l < j → total t ≤ Weights.Pure.word (Weights.blocks x l)) ∧
      k < total t ∧ Weights.prefixMass (lookup t) i ≤ k ∧
      k < Weights.cumulative (lookup t) i ∧ 0 < lookup t i := by
  intro i
  cases h : attempt t x with
  | none => simp [drawStatus, h, decodeStatus] at ht
  | some k =>
    have hi : i = Weights.Pure.ticket (lookup t) k := by
      change draw t fallback id x = _
      rw [Suffix.draw_eq, h]
      rfl
    have hh : Weights.firstAccepted (total t) (Weights.blocks x) = some k := by
      rwa [attempt, Weights.Pure.firstAccepted_eq] at h
    obtain ⟨j, he, hj⟩ := (Weights.firstAccepted_some_iff _ _).mp hh
    have interval := (Weights.ticket_eq_iff (lookup t)
      (Fin.cast (Weights.Pure.total_eq _) k) i).mp
        ((Weights.Pure.ticket_eq _ k).symm.trans hi.symm)
    refine ⟨j, ?_⟩
    simp only [Weights.Pure.word_eq, he]
    refine ⟨hj, k.isLt, interval.1, interval.2, ?_⟩
    have hp := interval.1.trans_lt interval.2
    unfold Weights.cumulative at hp
    omega

theorem drawStatus_map (r : ℕ) :
    ((fairTape t r).map (drawStatus t fallback f)).map Prod.snd = actual t fallback f r := by
  rw [PMF.map_comp]
  exact congrArg (PMF.map · (fairTape t r)) (funext fun x =>
    congrArg Prod.snd (drawStatus_eq t fallback f x))

private theorem mean_pure_ticket (A : Fin N → ℕ) (g : Fin N → ℝ) :
    Weights.mean (fun k => g (Weights.Pure.ticket A k)) =
      Weights.weighted (fun i => A i) g := by
  simp only [Weights.Pure.ticket_eq]
  exact (Weights.mean_equiv (finCongr (Weights.Pure.total_eq A))
    (fun k => g (Weights.ticket A k))).trans (Weights.mean_ticket A g)

/-- The full joint law, for all events on the exhaustion flag and payload.
The success term includes repetitions in the payload map. -/
theorem status_law (r : ℕ) (ht : 0 < total t) (E : Set (Bool × P)) :
    eventProb ((fairTape t r).map (drawStatus t fallback f)) E =
      (1 - Weights.reject (total t) ^ r) *
        Weights.law (fun i => lookup t i) (fun i => (false, f i)) E +
      Weights.reject (total t) ^ r * Weights.hit E (true, f fallback) := by
  let g := fun o => Weights.hit E (decodeStatus t fallback f o)
  rw [Suffix.fairTape, Suffix.uniform_event, Weights.prob]
  simp only [drawStatus, attempt, Weights.Pure.firstAccepted_eq]
  rw [Weights.mean_blocks (fun x : Weights.Tape (total t) r =>
    g (Weights.firstAccepted (total t) x)), Weights.firstAccepted_mean ht r g]
  exact congrArg (fun z => (1 - Weights.reject (total t) ^ r) * z +
    Weights.reject (total t) ^ r * g none)
    (mean_pure_ticket (lookup t) (fun i => Weights.hit E (false, f i)))

theorem fallback_exact (r : ℕ) (ht : 0 < total t) :
    eventProb (fairTape t r) {x | (drawStatus t fallback f x).1 = true} =
      Weights.reject (total t) ^ r := by
  simp only [drawStatus_eq, Option.isNone_iff_eq_none]
  exact Suffix.fallbackProb_eq t r ht

end Status

/-- Exact pushforward with the deterministic fallback, for the new builder. -/
theorem actual_mixture (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (hQ : 0 < Q)
    (b r : ℕ) (fallback : Fin N) (f : Fin N → P) (E : Set P) :
    let t := build v hN Q b
    let ρ := Weights.reject (total t) ^ r
    eventProb (actual t fallback f r) E =
      (1 - ρ) * Weights.law (fun i => lookup t i) f E + ρ * Weights.hit E (f fallback) := by
  intro t ρ
  have ht : 0 < total t := total_pos v hN Q b hQ
  rw [Suffix.actual_mixture _ _ _ _ ht, Suffix.fallbackProb_eq _ _ ht]

#print axioms decodeStatus
#print axioms drawStatus
#print axioms drawStatus_eq
#print axioms status_iff
#print axioms drawStatus_fallback
#print axioms drawStatus_success
#print axioms drawStatus_map
#print axioms mean_pure_ticket
#print axioms status_law
#print axioms fallback_exact
#print axioms actual_mixture

end CVPRelease.IntegerTable
