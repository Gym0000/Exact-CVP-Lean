import ExactCVP.ReleaseTurnStackBank

/-! # Reusing the real filtered scales and movement rows over successive trials -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open Positions (Ready firstList secondList)

/-- The only three arrays the trial scheduler decodes from its current memory. -/
structure Stock (F n : ℕ) (u : Memory) : Prop where
  cold : 265 ≤ (u 131).toNat ∧ (u 131).toNat + 2*(u 132).toNat ≤ F
  hot : 265 ≤ (u 119).toNat ∧ (u 119).toNat + 2*(u 115).toNat ≤ F
  moves : 265 ≤ (u 224).toNat ∧ (u 224).toNat + (u 105).toNat*n ≤ F
  shorter : (u 127).toNat ≤ (u 105).toNat

variable {F G m n k j : ℕ} {u v : Memory} {s : State} {c : Schedule} {A : Basis m n}
    {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)} {y : Coeff k}

/-- The trial gate itself supplies the lower bound. No padding or zeroing is inserted. -/
theorem ready (h : Ready c A t x us s) :
    Entry (s.mem 212).toNat s.mem ∧ Stock (s.mem 212).toNat n s.mem := by
  obtain ⟨z, b, state, old, pass⟩ := h.previous
  obtain ⟨a, f, r, w, input, step, phys⟩ := state.previous
  have above : 265 ≤ a.free := by
    have := Input.fields_count_le A t
    have left := input.layout.consumed
    have middle := input.layout.matrix
    have right := input.layout.transformation
    unfold SafeStart.free SafeStart.F₀ SafeStart.a Input.fieldCount at left
    unfold Input.fieldCount at this
    omega
  have low : 265 ≤ CountGate.output A x a := above.trans input.old
  have endp := input.room
  have next : f ≤ b := by
    have eq := (phys.frame 212 (by decide)).trans step.pointer
    rw [old, Int.natCast_inj] at eq
    rw [eq, RawCache.dest, RawCache.base]
    omega
  have large : 265 ≤ b := low.trans ((Nat.le_add_right ..).trans (endp.trans next))
  have raw : s.mem 224 = (CountGate.output A x a : ℤ) :=
    (pass.stable 224 (.inr (.inl (by decide)))).trans phys.result.input.base
  have samp := h.samples.1
  have bottom := (GridSwitch.nextBound (replay A x n).basis c b).1
  have hi : 265 ≤ (s.mem 212).toNat := by rw [pass.cursor, Int.toNat_natCast]; exact large.trans bottom
  refine ⟨⟨hi, ?_, h.clean⟩, ?_, ?_, ?_, samp.range.2⟩
  · rw [pass.cursor, Int.toNat_natCast]
  · rw [pass.coldBase, pass.coldCount, pass.cursor]
    simp only [Int.toNat_natCast, GridSwitch.next, GridSwitch.upperBase, GridSwitch.listAt,
      GridFilter.dest]
    omega
  · rw [pass.hotBase, pass.hotCount, pass.cursor]
    simp only [Int.toNat_natCast, GridSwitch.next, GridSwitch.upperBase, GridSwitch.listAt,
      GridFilter.dest]
    omega
  · rw [raw, Int.toNat_natCast, ← samp.fullLength, pass.cursor, Int.toNat_natCast]
    exact ⟨low, endp.trans (next.trans bottom)⟩

theorem Resumed.stock (h : Resumed F outer u y v) (src : Stock F n u) (le : F ≤ G) :
    Stock G n v := by
  constructor
  · rw [h.reg (i := 131) (by decide), h.reg (i := 132) (by decide)]
    exact ⟨src.cold.1, src.cold.2.trans le⟩
  · rw [h.reg (i := 119) (by decide), h.reg (i := 115) (by decide)]
    exact ⟨src.hot.1, src.hot.2.trans le⟩
  · rw [h.reg (i := 224) (by decide), h.reg (i := 105) (by decide)]
    exact ⟨src.moves.1, src.moves.2.trans le⟩
  · rw [h.reg (i := 127) (by decide), h.reg (i := 105) (by decide)]
    exact src.shorter

theorem same_scales (h : Protected F u v) (base : 265 ≤ j) (endp : j+2*k ≤ F) :
    (List.range k).map (GridRAM.pairValue v j) = (List.range k).map (GridRAM.pairValue u j) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  unfold GridRAM.pairValue
  simp only [h.prior _ (by omega : 265 ≤ j+2*i) (by omega),
    h.prior _ (by omega : 265 ≤ j+2*i+1) (by omega)]

theorem same_moves (h : Protected F u v) (base : 265 ≤ j) (endp : j+k*n ≤ F) :
    MoveStream.read v n j k = MoveStream.read u n j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at endp
    rw [MoveStream.read, MoveStream.read, ih (by omega) (by omega)]
    exact congrArg (fun r => r :: MoveStream.read u n (j+n) k)
      (funext fun i => h.prior _ (by omega) (by omega))

theorem Resumed.arrays (h : Resumed F outer u y v) (src : Stock F n u) :
    firstList v = firstList u ∧ secondList v = secondList u ∧
    GridArgs.hotRows n v = GridArgs.hotRows n u ∧ GridArgs.coldRows n v = GridArgs.coldRows n u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold firstList
    rw [h.reg (i := 131) (by decide), h.reg (i := 132) (by decide)]
    exact same_scales h.toProtected src.cold.1 src.cold.2
  · unfold secondList
    rw [h.reg (i := 119) (by decide), h.reg (i := 115) (by decide)]
    exact same_scales h.toProtected src.hot.1 src.hot.2
  · unfold GridArgs.hotRows
    rw [h.reg (i := 224) (by decide), h.reg (i := 105) (by decide)]
    exact same_moves h.toProtected src.moves.1 src.moves.2
  · unfold GridArgs.coldRows
    rw [h.reg (i := 224) (by decide), h.reg (i := 127) (by decide)]
    exact same_moves h.toProtected src.moves.1 ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ src.shorter) _).trans src.moves.2)

theorem Resumed.turns (h : Resumed F outer u y v) (src : Stock F n u)
    (A : Basis m n) (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    Positions.actual A t v search = Positions.actual A t u search := by
  obtain ⟨cold, hot, all, part⟩ := h.arrays src
  have direct : GridArgs.directCall A t RecPlan.fair v = GridArgs.directCall A t RecPlan.fair u := by
    funext q
    simp only [GridArgs.directCall, part, h.reg (i := 121) (by decide),
      h.reg (i := 124) (by decide), h.reg (i := 126) (by decide)]
  have trial : GridArgs.hotTrial A t RecPlan.fair v search =
      GridArgs.hotTrial A t RecPlan.fair u search := by
    funext d q
    simp only [GridArgs.hotTrial, GridArgs.hotCall, all, h.reg (i := 120) (by decide),
      h.reg (i := 123) (by decide), h.reg (i := 126) (by decide)]
  simp only [Positions.actual, cold, hot, direct, trial, GridArgs.margin,
    h.reg (i := 122) (by decide), h.reg (i := 125) (by decide)]

/-- After a real return the next trial sees exactly the original scheduler law. -/
theorem trial_return (input : Ready c A t x us s) (h : Resumed (s.mem 212).toNat outer s.mem y v)
    (Z : Program) (T : ℕ → ℕ) :
    (∃ G, Entry G v ∧ Stock G n v ∧ (s.mem 212).toNat + 43 ≤ G) ∧
    Positions.walk (replay A x n).basis t v c Z T = StreamGate.walk (replay A x n).basis t c Z T us := by
  obtain ⟨entry, src⟩ := ready input
  obtain ⟨G, le, again, _⟩ := h.again entry.high
  refine ⟨⟨G, again, h.stock src (by unfold top at le; omega), le⟩, ?_⟩
  rw [← input.law Z T, Positions.walk, h.turns src, Positions.walk]

#print axioms ready
#print axioms Resumed.arrays
#print axioms Resumed.turns
#print axioms trial_return

end CVPRelease.TurnStack
