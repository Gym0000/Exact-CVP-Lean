import ExactCVP.ReleasePickTicketLoop

/-! # The complete sampler and its reusable memory contract -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}

/-- Both result registers refer to this same input string. All input registers,
the entire original tape and every cumulative cell remain available. -/
structure Result (base src : ℕ) (A : Fin n → ℕ) (i₀ : Fin n)
    (x : Weights.FlatTape (total A) r) (u : Memory) : Prop
    extends Entry u base src A i₀ x where
  answer : u 215 = ((drawBits A i₀ x).val : ℤ)
  status : u 216 = ((firstAccepted (total A) (Weights.blocks x)).isNone.toNat : ℤ)

theorem Result.exhausted (h : Result base src A i₀ x u) :
    u 216 = 1 ↔ ∀ j : Fin r, total A ≤ word (Weights.blocks x j) := by
  rw [h.status, Weights.Pure.firstAccepted_eq]
  simp only [Weights.Pure.word_eq, ← Weights.firstAccepted_none_iff]
  cases Weights.firstAccepted (total A) (Weights.blocks x) <;> simp

theorem Result.on_exhaustion (h : Result base src A i₀ x u) (flag : u 216 = 1) :
    u 215 = (i₀.val : ℤ) ∧ used (total A) (Weights.blocks x) = r := by
  have none : firstAccepted (total A) (Weights.blocks x) = none := by
    rw [h.status] at flag
    cases he : firstAccepted (total A) (Weights.blocks x) with
    | none => rfl
    | some k => simp [he] at flag
  refine ⟨?_, used_all _ none⟩
  rw [h.answer, drawBits, Weights.Pure.draw, none]

/-- On success the physical row is the first strict upper cut of the first
in-range word. No zero-mass row can pass this test. -/
theorem Result.on_success (h : Result base src A i₀ x u) (flag : u 216 = 0) :
    let i := drawBits A i₀ x
    ∃ j : Fin r,
      let t := word (Weights.blocks x j)
      (∀ l, l < j → total A ≤ word (Weights.blocks x l)) ∧
        t < total A ∧ Weights.prefixMass A i ≤ t ∧ t < Weights.cumulative A i ∧
        0 < A i ∧ u 215 = (i.val : ℤ) ∧
        Prefix.TicketCell u base n t i.val := by
  intro i
  rw [h.status] at flag
  cases he : firstAccepted (total A) (Weights.blocks x) with
  | none => simp [he] at flag
  | some k =>
    have hi : i = Weights.Pure.ticket A k := by
      unfold i drawBits Weights.Pure.draw
      rw [he]
    rw [Weights.Pure.firstAccepted_eq] at he
    obtain ⟨j, hit, prev⟩ := (Weights.firstAccepted_some_iff _ _).mp he
    have idx : Ticket.index (Weights.cumulative A) k.val = i.val := by
      rw [Lookup.index_pure A k.isLt, hi]
    obtain ⟨low, high⟩ := (Lookup.index_iff A _ _).mp idx
    refine ⟨j, ?_⟩
    simp only [Weights.Pure.word_eq, hit]
    refine ⟨prev, k.isLt, low, high, ?_, h.answer, i.isLt, ?_, ?_⟩
    · unfold Weights.cumulative at high
      omega
    · intro l hl
      let a : Fin n := ⟨l, hl.trans i.isLt⟩
      exact (h.cells a).le.trans (Int.ofNat_le.mpr
        ((Weights.cumulative_le_prefix A (show a < i from hl)).trans low))
    · rw [h.cells i]
      exact Int.ofNat_lt.mpr high

/-- Full physical path with a tape-dependent clock and ordered list of every load. -/
theorem pick_path (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (e : Entry m base src A i₀ x) :
    ∃ u, Ticket.Path w writes pickText m u (ticks A x) (reads base src A x) ∧
      Result base src A i₀ x u := by
  obtain ⟨v, f, ready⟩ := prepare_path pos b e
  obtain ⟨u, g, out⟩ := attempts_path pos b ready
  exact ⟨u, f.seq g, e.frame b (f.frame.trans g.frame), out.row, out.flag⟩

/-- The caller's budget is independent of the bit values. -/
theorem pick_runs (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (e : Entry m base src A i₀ x) :
    Runs w pickText m (budget n (total A) r) writes (Result base src A i₀ x) := by
  obtain ⟨_, f, out⟩ := pick_path pos b e
  exact f.runs (ticks_le A x) out

theorem pick_prefix (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (e : Entry m base src A i₀ x) :
    PrefixIn pickText m (ticks A x) writes := by
  obtain ⟨_, f, _⟩ := pick_path pos b e
  exact f.prefixIn

/-- Replace only the tape descriptor and contents for a subsequent draw.
This accepts a different attempt count, fallback register and price window. -/
theorem Table.again (tab : Table m base A) (pos : 0 < total A)
    (b : Bounds w base n src r (total A)) (count : m 212 = (r : ℤ))
    (start : m 213 = (src : ℤ)) (fallback : m 214 = (i₀.val : ℤ))
    (tape : Pilot.B.Tagged m src (List.ofFn x)) :
    Runs w pickText m (budget n (total A) r) writes (Result base src A i₀ x) :=
  pick_runs pos b ⟨tab, count, start, fallback, tape⟩

/-- The data width need only cover the total and the attempt counter. -/
def window (base n src r T : ℕ) : Window :=
  ⟨258, max 258 (max (base+n) (src + r * Nat.clog 2 T)), max T.size r.size, by decide⟩

theorem window_bounds (hb : 256 < base) (hs : 256 < src) :
    Bounds (window base n src r T) base n src r T :=
  Bounds.of_high hb hs ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..)) (le_max_left ..) (le_max_right ..)

/-- Standalone call with a concrete address limit and data width. -/
theorem runs (pos : 0 < total A) (hb : 256 < base) (hs : 256 < src)
    (e : Entry m base src A i₀ x) :
    Runs (window base n src r (total A)) pickText m (budget n (total A) r) writes
      (Result base src A i₀ x) :=
  pick_runs pos (window_bounds hb hs) e

#print axioms Result.on_success
#print axioms Result.exhausted
#print axioms Result.on_exhaustion
#print axioms pick_path
#print axioms pick_runs
#print axioms pick_prefix
#print axioms Table.again
#print axioms runs

end CVPRelease.PickTicket
