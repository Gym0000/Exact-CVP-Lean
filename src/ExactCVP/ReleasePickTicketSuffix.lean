import ExactCVP.ReleasePickTicketPlaced

/-! # Interface to suffix tables, bounded rejection and the integer builder -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

open Weights.Pure (total firstAccepted drawBits word)
variable {n base src r T : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (total A) r}
variable {P : Program} {s z v : State}

variable {p : ℕ} {t : Suffix.Table n}

/-- The five input registers and tagged tape, before specifying the cumulative cells. -/
structure Request (m : Memory) (base src : ℕ) (n r : ℕ) (i₀ : Fin n)
    {T : ℕ} (x : Weights.FlatTape T r) : Prop where
  ptr : m 210 = (base : ℤ)
  len : m 211 = (n : ℤ)
  count : m 212 = (r : ℤ)
  start : m 213 = (src : ℤ)
  fallback : m 214 = (i₀.val : ℤ)
  tape : Pilot.B.Tagged m src (List.ofFn x)

/-- Direct use of an existing prefix result, with no need for the old
accumulator or any bound on the size of the original weight elements. -/
theorem entry_of_prefix (built : Prefix.PrefixResult m p base (List.ofFn A) u)
    (req : Request u base src n r i₀ x) : Entry u base src A i₀ x :=
  ⟨⟨req.ptr, req.len, Lookup.cell_eq built⟩, req.count, req.start, req.fallback, req.tape⟩

theorem after_prefix (pos : 0 < total A) (b : Bounds w base n src r (total A))
    (built : Prefix.PrefixResult m p base (List.ofFn A) u)
    (req : Request u base src n r i₀ x) :
    Runs w pickText u (budget n (total A) r) writes (Result base src A i₀ x) :=
  pick_runs pos b (entry_of_prefix built req)

/-- The row and flag agree jointly with the status-aware executable sampler.
A success may return the fallback row with a different flag. -/
theorem Result.suffix {x : Suffix.Tape t r}
    (out : Result base src (Suffix.lookup t) i₀ x u) :
    u 215 = ((Suffix.drawIndex t i₀ x).val : ℤ) ∧
    u 216 = ((Suffix.attempt t x).isNone.toNat : ℤ) ∧
    (decide (u 216 = 1), (u 215).toNat) =
      IntegerTable.drawStatus t i₀ Fin.val x := by
  refine ⟨out.answer, out.status, ?_⟩
  rw [IntegerTable.drawStatus_eq]
  change (_, _) = ((Suffix.attempt t x).isNone, (Suffix.drawIndex t i₀ x).val)
  rw [show u 215 = ((Suffix.drawIndex t i₀ x).val : ℤ) from out.answer,
      show u 216 = ((Suffix.attempt t x).isNone.toNat : ℤ) from out.status, Int.toNat_natCast]
  cases (Suffix.attempt t x).isNone <;> rfl

theorem suffix_runs {x : Suffix.Tape t r} (pos : 0 < Suffix.total t)
    (b : Bounds w base n src r (Suffix.total t)) (e : Entry m base src (Suffix.lookup t) i₀ x) :
    Runs w pickText m (budget n (Suffix.total t) r) writes (fun u =>
      Result base src (Suffix.lookup t) i₀ x u ∧
      u 215 = ((Suffix.drawIndex t i₀ x).val : ℤ) ∧
      u 216 = ((Suffix.attempt t x).isNone.toNat : ℤ) ∧
      (decide (u 216 = 1), (u 215).toNat) = IntegerTable.drawStatus t i₀ Fin.val x) :=
  (pick_runs pos b e).result fun _ _ out => ⟨out, out.suffix⟩

/-- The size bound for the materialized integer table follows from the row count
and precision. The scale need only be positive, and precision may be zero. -/
theorem integer_bounds {scores : Fin n → ℚ} {hn : 0 < n} {Q : ℚ} {b : ℕ}
    (hQ : 0 < Q) (hb : 256 < base) (hs : 256 < src) (fit : base + n ≤ w.hi)
    (tape : src + Suffix.tapeBits (IntegerTable.build scores hn Q b) r ≤ w.hi)
    (width : max (Nat.clog 2 n + b + 1) r.size ≤ w.width) :
    Bounds w base n src r (Suffix.total (IntegerTable.build scores hn Q b)) :=
  Bounds.of_high hb hs fit tape ((IntegerTable.total_size scores hn Q b hQ
    (Nat.le_pow_clog (by decide : 1 < 2) n)).2.trans ((le_max_left ..).trans width))
    ((le_max_right ..).trans width)

/-- Consume the cumulative materialization of the actual integer series table.
Every cell is supplied by the certified prefix builder. -/
theorem integer_after_prefix (scores : Fin n → ℚ) (hn : 0 < n) (Q : ℚ) (hQ : 0 < Q) (b : ℕ)
    (x : Suffix.Tape (IntegerTable.build scores hn Q b) r)
    (built : Prefix.PrefixResult m p base
      (List.ofFn (Suffix.lookup (IntegerTable.build scores hn Q b))) u)
    (req : Request u base src n r i₀ x) (hb : 256 < base) (hs : 256 < src) :
    let tab := IntegerTable.build scores hn Q b
    Runs (window base n src r (Suffix.total tab)) pickText u (budget n (Suffix.total tab) r)
      writes (fun v => Result base src (Suffix.lookup tab) i₀ x v ∧
        v 215 = ((Suffix.drawIndex tab i₀ x).val : ℤ) ∧
        v 216 = ((Suffix.attempt tab x).isNone.toNat : ℤ) ∧
        (decide (v 216 = 1), (v 215).toNat) = IntegerTable.drawStatus tab i₀ Fin.val x) :=
  suffix_runs (IntegerTable.total_pos scores hn Q b hQ) (window_bounds hb hs)
    (entry_of_prefix built req)

#print axioms entry_of_prefix
#print axioms after_prefix
#print axioms Result.suffix
#print axioms suffix_runs
#print axioms integer_bounds
#print axioms integer_after_prefix

end CVPRelease.PickTicket
