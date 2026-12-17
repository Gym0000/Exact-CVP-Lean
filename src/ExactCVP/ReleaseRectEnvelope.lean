import ExactCVP.ReleaseRectSetup
import ExactCVP.ReleaseGroupCredit
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseRectEnvelopeGroups
import ExactCVP.ReleaseRectEnvelopeEdges

/-!
# A uniform envelope for resident online rectangles

* `widths` derives the two widths used in the concrete bill from the
  cleared matrix, both targets, the shift and all coefficient rows.
  `prepare_bounded` also handles rational source entries.
* `bill_split` prices setup, the scheduled search, and recovery separately.
  `limit_le` uses a single `Unit` for every visit. The parameters g and w
  bound the cleared data and coefficients, P bounds the PC in bits, and
  U bounds the initial frontier in bits.
* `contract` uses the same distribution for execution, observation,
  cost and the next clean cursor. `first` accepts source regions in
  memory. `execute_key` and `after_credit` supply the online answer law.
* `aggregate`, `trace_bound`, `online_bound` and `paid_prefix` cover
  arbitrary paid histories, including prefixes discarded at a rejection.
  They count the rectangle segments. The group preparation instructions
  and the debit test have their own charges.
* `group_visit` and `iterate_groups` also include fresh space for the slice
  and both deduplication passes between calls. For this layout use
  `groupBits n m U` as the last argument of `Unit` and `group_unit_rate`
  for its rate.
* `uniform` fixes one clock and constant before quantifying over inputs.
  `unit_rate_of_rank` allows the local rank to vary. `history_rate`
  bounds the sums of actual costs at the original rank.

There is no new instruction or clock port. In the customary placement
the caller reserves [F,F+66), uses p.free = F+66, and takes the next F
from word 111. Using any shorter reservation also satisfies the bounds.
-/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits gamma block)
open LinftySVP.Algorithm (Program State WellFormed run)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open CVPRelease.Flow (Exit Segment)
open RectSetup (Bank Raw Physical Complete Result)
open Spec (Coeff)

variable {n m a b v q g w P U K base Q F : ℕ} {c : Schedule}
  {p : Bank} {H Z : Program} {s : State} {T : ℕ → ℕ} {ρ δ : ℝ}
  {C : Twice.Cleared m n} {R : Twice.Tables n a b v} {D : RecoverRows.Arrays n a b q}
  {h : Coeff n} {ν : PMF (Exit (RecoverRows.Answer a b v n))}

/-- The deterministic setup path and its physical prefix belong to
the decomposition of this very paid segment. -/
theorem Paid.setup (e : Paid H Z T c K g w P U base Q F p C D R h s ν) :
    let k := RectSetup.ticks n
    ∃ t μ, RectSetup.Return H p C D R h s t ∧ RectSetup.Recovery H Z T c K p C D R h t μ ∧
      ν = μ.map (Exit.after k) ∧ run H k s = PMF.pure t ∧
      Runs (RectSetup.window p n a b v m) RectSetup.text s.mem k RectSetup.writes
        (fun u => u = t.mem ∧ RectSetup.Published p n a b v m u ∧ Raw p C D R h u) ∧
      PrefixIn RectSetup.text s.mem k RectSetup.writes ∧
      SameOutside RectSetup.writes s.mem t.mem ∧
      t.time ≤ s.time + RectSetup.fee p n a b v m s.pc ∧
      ∀ i ≤ k, ∀ u ∈ (run H i s).support, Raw p C D R h u.mem ∧
        SameOutside RectSetup.writes s.mem u.mem ∧ ∀ j ≥ 265, u.mem j = s.mem j := by
  obtain ⟨t, μ, prep, part, eq⟩ := e.complete.traced
  exact ⟨t, μ, prep, part, eq, prep.run_eq, prep.runs, prep.path.writes,
    prep.path.frame, prep.time, prep.inputs⟩

/-- Full placed call at any credit level, with an upper bound on the
true bill and all supported exits. The same bound works at every visit.
The only old-frontier quantity in the price is the initial bit bound U. -/
theorem contract (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (input : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (RectSetup.program s.pc Z))
    (counts : Counts c n a b v q) (data : C.Bounded g) (words : RecoverRows.Width D R h w)
    (site : s.pc.size ≤ P) (cur : Cursor c n m g w U base Q F)
    (lo : F ≤ p.free) (reserve : p.free ≤ F+66)
    (ok : Meter.tile c n * TileCount.volume n v (a,b) ≤ Q) :
    let d := Meter.tile c n * TileCount.volume n v (a,b)
    let cap := (1 + d) * Unit c K Z n m g w P U
    ∃ μ, Paid H Z T c K g w P U base Q F p C D R h s μ ∧
      Complete H Z T c K p C D R h s μ ∧ RectSetup.limit c K Z s.pc p C D R h ≤ cap ∧
      Segment H s cap μ ∧
      μ.map (fun y => RecoverRows.observe p.decoder n y.state.mem) =
        (((R.input C h).search (Nat.two_pow_pos (block n))).law Z T).map
          (fun i => (Rectangle.indices i, R.decode h i)) ∧
      ∀ y ∈ μ.support, Result Z p C D R h s y ∧ y.ticks + 1 ≤ cap ∧
        y.state.time + 1 ≤ s.time + cap ∧ y.state.peak ≤ s.peak + 2 * cap ∧
        ∃ next : ℕ, y.state.mem 111 = (next : ℤ) ∧ p.free + n ≤ next ∧
          next ≤ F + capacity c n m g w ∧ Guest.Clean next y.state.mem ∧
          SameOutside (RectSetup.changes p next) s.mem y.state.mem ∧
          Cursor c n m g w U base (Q - d) next ∧ next.size ≤ cursorBits c n m g w U := by
  intro d cap
  obtain ⟨μ, e⟩ := execute fit calls rate input live well here counts data words site cur lo reserve ok
  refine ⟨μ, e, e.complete, e.limit, e.physical, e.complete.observed, ?_⟩
  intro y hy
  have out := e.all y hy
  obtain ⟨j, ptr, _, low, high, clean, frame, follow, bits⟩ := out.tail
  have dt : y.state.time - s.time ≤ cap := Nat.sub_le_iff_le_add'.mpr (Nat.le_of_succ_le out.time)
  exact ⟨out.result, out.ticks, out.time, out.peak.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ dt) _), j, ptr, low, high, clean, frame, follow, bits⟩

/-- Recover the coefficient hypotheses from the three signed regions
of the entry memory. Neither representative ID array is scanned for a
maximum, and no generated score appears in these hypotheses. -/
theorem memory_width (input : Physical p q C R h s.mem)
    (xs : Edge.RegionFits s.mem p.coeff (q*n) w)
    (ys : Edge.RegionFits s.mem p.other (v*n) w)
    (shift : Edge.RegionFits s.mem p.shift n w) :
    RecoverRows.Width input.data R h w := by
  refine ⟨xs.rows, ?_, ?_⟩
  · intro i j
    rw [← input.other i j]
    exact ys.rows i j
  · intro j
    rw [← input.shift j]
    exact shift _ j.isLt

/-- A direct invocation from an initial address and any available balance.
There is no cursor invariant to supply for a first call. -/
theorem first (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (input : Physical p q C R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (RectSetup.program s.pc Z))
    (counts : Counts c n a b v q) (data : C.Bounded g)
    (xs : Edge.RegionFits s.mem p.coeff (q*n) w)
    (ys : Edge.RegionFits s.mem p.other (v*n) w)
    (shift : Edge.RegionFits s.mem p.shift n w)
    (lo : F ≤ p.free) (reserve : p.free ≤ F+66) (credit : Q ≤ Meter.limit c n)
    (ok : Meter.tile c n * TileCount.volume n v (a,b) ≤ Q) :
    ∃ μ, Paid H Z T c K g w s.pc.size F.size F Q F p C input.data R h s μ :=
  execute fit calls rate input.raw live well here counts data (memory_width input xs ys shift)
    le_rfl (Cursor.initial le_rfl credit) lo reserve ok

/-- One solver clock, one constant and one unit cost formula work at
all input lengths, ranks, placements, visits and balances. -/
theorem uniform (fit : Fits c ρ δ) (solver : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), Signed.Calls Z T ∧ 0 < K ∧
      (∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ)) ∧
      (∀ {M G W P U : Cost}, HasRate M 0 → HasRate G 0 → HasRate W 0 →
        HasRate P 0 → HasRate U 0 →
        HasRate (fun n j => Unit c K Z n (M n j) (G n j) (W n j) (P n j) (U n j)) 0 ∧
        HasRate (fun n j => total c K Z n (M n j) (G n j) (W n j) (P n j) (U n j))
          (1 - gamma c)) ∧
      ∀ {n m a b v q g w P U base Q F : ℕ} {H : Program} {s : State} {p : Bank}
        {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
        {R : Twice.Tables n a b v} {h : Coeff n},
        Raw p C D R h s.mem → s.halted = false → WellFormed s →
        Guest.Placed H s.pc (RectSetup.program s.pc Z) → Counts c n a b v q →
        C.Bounded g → RecoverRows.Width D R h w → s.pc.size ≤ P →
        Cursor c n m g w U base Q F → F ≤ p.free → p.free ≤ F+66 →
        Meter.tile c n * TileCount.volume n v (a,b) ≤ Q →
        ∃ μ, Paid H Z T c K g w P U base Q F p C D R h s μ := by
  obtain ⟨τ, k, hk, rate, calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨τ, k, calls, hk, rate, ?_, ?_⟩
  · intro M G W P U hm hg hw hp hu
    exact ⟨unit_rate c k Z hm hg hw hp hu, total_rate fit k Z hm hg hw hp hu⟩
  · intro n m a b v q g w P U base Q F H s p C D R h
    exact execute fit calls rate

#print axioms RectSetup.text
#print axioms RectSetup.program
#print axioms RecoverRows.program
#print axioms Rectangle.program
#print axioms GroupCredit.code
#print axioms Unit
#print axioms capacity
#print axioms cursorBits
#print axioms price
#print axioms total
#print axioms widths
#print axioms bill_le
#print axioms limit_le
#print axioms Paid.setup
#print axioms contract
#print axioms memory_width
#print axioms first
#print axioms uniform
#print axioms execute_key
#print axioms after_credit
#print axioms aggregate
#print axioms trace_bound
#print axioms online_bound
#print axioms group_visit
#print axioms group_unit_rate
#print axioms iterate_groups
#print axioms unit_rate_bits
#print axioms total_rate
#print axioms history_rate
#print axioms Boundary.exact_credit
#print axioms Boundary.zero_stride
#print axioms Boundary.large_counts

end CVPRelease.RectEnvelope
