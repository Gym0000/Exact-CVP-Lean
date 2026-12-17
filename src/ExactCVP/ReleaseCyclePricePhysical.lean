import ExactCVP.ReleaseCyclePriceBound

/-!
# From the concrete cap to supported machine returns

This interface starts with the resident encoding. The price concerns the
segment ending at the live instruction following the cycle. The host may
continue from that state with the actual remaining fuel.
-/

namespace CVPRelease.CyclePrice

open LinftySVP.Algorithm CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVPRelease.Flow
open scoped ENNReal

variable {H Z : Program} {s : State} {N h K w base dst tape p F : ℕ}
  {T : ℕ → ℕ} {δ θ : ℝ}

/-- A signed task supplies the required height bound from its three
edge widths. This estimate is independent of its decoder. -/
theorem task_rate {β : Type*} {j : Truncate.Task N β} (Z : Program) (pc : ℕ)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hw : TilePrice.TaskWidth w j)
    (room : VoteEnter.Layout N (padSize N (height (encode j.ab j.bc j.ca))) base dst p F) :
    let h := height (encode j.ab j.bc j.ca)
    let cost := Cycle.cap Z pc N h base p F T
    let C := coefficient K w N.size (addressBits F) (addressBits pc) Z.length
    (cost.time : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
    (cost.ticks : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) :=
  padded_rate Z pc rate hθ hle hN (TilePrice.task_height_le hw) room

/-- The same solver time bound and constant work for every height,
choice of saving and placement, including those selected adaptively. -/
theorem triangle_rate (solver : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧ Signed.Calls Z T ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧
      ∀ (θ : ℝ), 0 < θ → θ ≤ min δ 1 →
      ∀ (pc N w h base dst p F : ℕ), 0 < N → h ≤ TilePrice.heightBound w N.size →
        VoteEnter.Layout N (padSize N h) base dst p F →
        let cost := Cycle.cap Z pc N h base p F T
        let C := coefficient K w N.size (addressBits F) (addressBits pc) Z.length
        (cost.time : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) ∧
        (cost.ticks : ℝ) ≤ C * (N : ℝ) ^ (3 - θ) := by
  obtain ⟨T, K, pos, rate, calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨T, K, pos, calls, rate, ?_⟩
  intro θ hθ hle pc N w h base dst p F hn hh room
  exact padded_rate Z pc rate hθ hle hn hh room

/-- Actual tick count, final clock and peak at an arbitrary supported
exit. The initial clock and peak are retained without normalization. -/
theorem exit_bounds {y : Exit (Option (Coord N))} {R : ℝ}
    (e : Cycle.End Z T s h base dst tape p F y)
    (time : ((Cycle.cap Z s.pc N h base p F T).time : ℝ) ≤ R)
    (ticks : ((Cycle.cap Z s.pc N h base p F T).ticks : ℝ) ≤ R) :
    (y.ticks : ℝ) ≤ R ∧ (y.state.time : ℝ) ≤ s.time + R ∧
      (y.state.peak : ℝ) ≤ s.peak + 2*R := by
  have elapsed : (↑(y.state.time - s.time : ℕ) : ℝ) ≤ R :=
    (Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr e.time)).trans time
  refine ⟨(Nat.cast_le.mpr e.ticks).trans ticks, (Nat.cast_le.mpr e.time).trans ?_,
    (Nat.cast_le.mpr e.peak).trans ?_⟩
  · rw [Nat.cast_add]
    exact add_le_add le_rfl time
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left elapsed (by norm_num))

/-- Price both counters and every return of the real placed search.
The endpoint retains the write frame, restored guest bank and sanitized
abort. The two marginal laws and success probability refer to this same
distribution, before any instruction of the continuation runs. -/
theorem physical (hn : 0 < N) (A B C : Edge N) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1)
    (hh : height (encode A B C) ≤ TilePrice.heightBound w N.size)
    (pl : Guest.Placed H s.pc (Cycle.code s.pc Z)) (live : s.halted = false) (wf : WellFormed s)
    (args : WalkInit.Input s.mem (encode A B C) base dst tape p F)
    (room : VoteEnter.Layout N (padSize N (height (encode A B C))) base dst p F) :
    let h := height (encode A B C)
    let cost := Cycle.cap Z s.pc N h base p F T
    let R := (coefficient K w N.size (addressBits F) (addressBits s.pc) Z.length : ℝ) *
      (N : ℝ) ^ (3 - θ)
    let best := decode hn (minimum (encode A B C) 0)
    (cost.time : ℝ) ≤ R ∧ (cost.ticks : ℝ) ≤ R ∧
    ∃ μ : PMF (Exit (Option (Coord N))),
      Segment H s cost.ticks μ ∧ μ.map Exit.value = Signed.law Z T hn A B C ∧
      μ.map (fun y => BlockABI.observe N y.state.mem) = Signed.law Z T hn A B C ∧
      (∀ y ∈ μ.support, Cycle.End Z T s h base dst tape p F y ∧
        (y.ticks : ℝ) ≤ R ∧ (y.state.time : ℝ) ≤ s.time + R ∧
        (y.state.peak : ℝ) ≤ s.peak + 2*R) ∧
      Walk.First A B C best ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Cycle.End Z T s h base dst tape p F y ∧
        BlockABI.observe N y.state.mem = some best} ∧
      ∀ b ≥ cost.ticks, run H b s = μ.bind (fun y => run H (b-y.ticks) y.state) := by
  obtain ⟨time, ticks⟩ := padded_rate Z s.pc rate hθ hle hn hh room
  obtain ⟨μ, segment, law, read, valid, first, hit, resume⟩ :=
    Cycle.physical hn A B C calls pl live wf args room
  exact ⟨time, ticks, μ, segment, law, read, fun y hy =>
    ⟨valid y hy, exit_bounds (valid y hy) time ticks⟩, first, hit, resume⟩

#print axioms task_rate
#print axioms triangle_rate
#print axioms exit_bounds
#print axioms physical

end CVPRelease.CyclePrice
