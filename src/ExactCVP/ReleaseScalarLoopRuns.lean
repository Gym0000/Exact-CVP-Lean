import ExactCVP.ReleaseScalarLoopResult

/-!
# Whole-call execution with a resident source

The certificate separates the actual setup time from the exact prefix
cost of the loop. It retains a single witness for execution, result,
footprint, all intermediate writes and the time budget.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)

variable {W : Window} {m u : Memory} {q c : ℚ} {w p src k : ℕ}
  {x : Scalar.Tape (tapeSize q c p)} {hq : 0 < q}

/-- In particular, the source bank and all registers 250 to 255 are protected. -/
theorem protected_cells (fr : SameOutside writes m u) (i : ℕ)
    (hi : i < 20 ∨ (100 ≤ i ∧ i < 200) ∨ (216 ≤ i ∧ i ≤ 224) ∨
      (248 ≤ i ∧ i ≠ 256)) : u i = m i :=
  fr i (by rw [mem_writes]; omega)

theorem input_frame (fr : SameOutside writes m u) (input : Input m q c p) : Input u q c p :=
  ⟨(protected_cells fr 220 (by decide)).trans input.qnum,
    (protected_cells fr 221 (by decide)).trans input.qden,
    (protected_cells fr 222 (by decide)).trans input.cnum,
    (protected_cells fr 223 (by decide)).trans input.cden,
    (protected_cells fr 224 (by decide)).trans input.precision⟩

theorem tags_frame {xs : List Bool} (high : 257 < src) (fr : SameOutside writes m u)
    (tags : Pilot.B.Tagged m src xs) : Pilot.B.Tagged u src xs :=
  fun i => (protected_cells fr (src+i.val) (by omega)).trans (tags i)

/-- The setup path fixes the value of `initial`. The two loop counters
and selection logic are included in the clock equation. -/
structure Accounting (W : Window) (m u : Memory) (x : Scalar.Tape (tapeSize q c p))
    (w k : ℕ) : Prop where
  split : ∃ v initial, Steps W Setup.text m v initial ∧ initial ≤ Setup.tickBound w p ∧
    Header v q c p ∧ k = initial + (4 + (elapsed x (used u) + 3))
  actual : k ≤ ticksFor q c w p (used u)
  cap : k ≤ ticks q c w p
  poly : k ≤ polynomial w p

/-- All input registers are read in place. In particular there is no
premise about the contents of the header or loop scratch on entry. -/
theorem certificate (b : Bounds W q c w p src) (input : Input m q c p)
    (base : m 225 = (src : ℤ)) (tags : Pilot.B.Tagged m src (List.ofFn x)) :
    ∃ u k, Steps W text m u k ∧ Accounting W m u x w k ∧ Result b.positive src x u ∧
      SameOutside writes m u ∧ PrefixIn text m k writes := by
  obtain ⟨v, initial, setup, budget, hdr, frame, pre⟩ :=
    Setup.setup_run b.room ((setup_le _ _).trans b.wide)
      b.positive b.precision b.qbits b.cbits input
  have data := tags_frame b.high (frame.mono (show Setup.writes ⊆ writes from
    Finset.subset_union_left)) tags
  obtain ⟨z, start, pos, initFrame, initPre⟩ :=
    start_exact b hdr ((Setup.preserved frame).2.1.trans base) data
  obtain ⟨d, a, stop, plan, u, path, final, lastFrame, lastPre⟩ := loop_exact b pos
  have result := final.result (hq := b.positive) stop plan
  have eq : used u = d := by rw [used, final.position.regs.counter, Int.toNat_natCast]
  have account : Accounting W m u x w (initial + (4 + (elapsed x d + 3))) := by
    have act : initial + (4 + (elapsed x d + 3)) ≤ ticksFor q c w p (used u) := by
      rw [eq]
      exact Nat.add_le_add budget (Nat.add_le_add_left
        (Nat.add_le_add_right (elapsed_le b.precision x stop.bounds.2) _) _)
    have cap := act.trans (show ticksFor q c w p (used u) ≤ ticks q c w p from
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ result.bounds.2) _) _) _)
    exact ⟨⟨v, initial, setup, budget, hdr, by rw [eq]⟩, act, cap,
      cap.trans (ticks_le c b.positive b.qbits b.precision)⟩
  have wr := prefixIn_mono (prefixIn_seq start initPre lastPre)
    (Finset.union_subset aux_subset (Finset.Subset.refl _))
  exact ⟨u, _, setup.seq (start.seq path), account, result,
    frame_union_trans frame ((initFrame.mono aux_subset).trans lastFrame),
    prefixIn_seq setup pre wr⟩

theorem runs_of_bounds (b : Bounds W q c w p src) (input : Input m q c p)
    (base : m 225 = (src : ℤ)) (tags : Pilot.B.Tagged m src (List.ofFn x)) :
    Runs W text m (ticks q c w p) writes (Result b.positive src x) := by
  obtain ⟨u, k, path, account, result, frame, wr⟩ := certificate b input base tags
  exact ⟨u, k, path, account.cap, result, frame, wr⟩

/-- Full library contract with a caller-provided charging window. -/
theorem runs_of_width (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : Input m q c p) (base : m 225 = (src : ℤ)) (high : 257 < src)
    (tags : Pilot.B.Tagged m src (List.ofFn x))
    (room : src + tapeSize q c p ≤ W.hi) (wide : width (w+p) ≤ W.width) :
    Runs W text m (ticks q c w p) writes (Result hq src x) :=
  runs_of_bounds ⟨hq, hp, hw, hc, high, room, wide⟩ input base tags

/-- A minimal address window. This has no trailing workspace. -/
def window (src len t : ℕ) (high : 257 < src) : Window :=
  ⟨src, src + len, width t, high⟩

theorem runs (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : Input m q c p) (base : m 225 = (src : ℤ)) (high : 257 < src)
    (tags : Pilot.B.Tagged m src (List.ofFn x)) :
    Runs (window src (tapeSize q c p) (w+p) high) text m (ticks q c w p) writes
      (Result hq src x) :=
  runs_of_width hq hp hw hc input base high tags le_rfl le_rfl

end CVPRelease.ScalarLoop
