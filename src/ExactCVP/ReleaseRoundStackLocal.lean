import ExactCVP.ReleaseRoundStackLibrary

/-! # Connecting local data and allocation bounds to the worker obligations -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Memory State Program bits)
open RoundImage (Core Body Base)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n pc F inc K L k extra : ℕ} {P : Program} {body : Body} {r : Core m n}
    {a z : State} {y : Coeff n} {p : PMF (Coeff n)} {μ : PMF (Exit (Coeff n))}

/-- A worker may budget its allocation relative to its own entry cursor.
The same stage and the same exit measure meet the caller's larger budget. -/
theorem allocate (stage : Stage P a k p (Output body a (F+38) (F+38+extra) r.width) μ)
    (fits : 38 + extra ≤ inc) :
    Stage P a k p (Output body a (F+38) (F+inc) r.width) μ :=
  TurnStack.post_of_stage stage (fun _ _ out => out.budget fits)

/-- The actual return supplies the score width, both nonnegative pointers,
and the decoded coefficient without using any saved low register. -/
theorem Output.score (h : Output body a K L r.width y z) (base : Base r) (room : L ≤ r.top) :
    bits (CVPBase.Distance.key r.B r.t y) ≤ ScoreRAM.scoreWidth r.width m n ∧
    bits (z.mem 217) ≤ r.top.size ∧ bits (z.mem 225) ≤ r.top.size ∧
    OrientFork.read n z.mem = y := by
  obtain ⟨q, G, ptr, stop, _, bound, _, row⟩ := h.data
  have endAt : q+n ≤ G := row.finish
  rw [ptr, stop]
  exact ⟨ScoreRAM.score_bits base.source.hx base.source.hv row.fit,
    Nat.size_le_size (show q ≤ r.top by omega), Nat.size_le_size (bound.trans room),
    h.returned.row.read_eq⟩

/-- Enough to use an implementation which supplies a resident row with a
separate width proof. The clean frontier need only be bounded additively. -/
theorem output_of_returned (h : TurnStack.Returned K a.mem y z.mem)
    (live : z.halted = false) (atEnd : z.pc = a.pc + (body a.pc).length)
    (high : 265 ≤ (z.mem 217).toNat) (limit : (z.mem 225).toNat ≤ K+extra)
    {w : ℕ} (fit : Edge.Fits w y) :
    Output body a K (K+extra) w y z := by
  obtain ⟨q, G, ptr, stop, _, lo, bound, data, clean⟩ := h.row.pointer
  rw [ptr, Int.toNat_natCast] at high
  rw [stop, Int.toNat_natCast] at limit
  exact ⟨h.toProtected, live, atEnd, q, G, ptr, stop, lo, limit, clean,
    ⟨high, bound, data, fit⟩⟩

/-- The push changes the link, so use only agreement on the high interval
for these arrays. Each branch needs the range of its own movement list. -/
theorem Start.moves (h : Start P r body pc F inc a) {j count : ℕ}
    (lo : 265 ≤ j) (hi : j+count*n ≤ r.floor) :
    MoveStream.read a.mem n j count = MoveStream.read r.source n j count := by
  induction count generalizing j with
  | zero => rfl
  | succ count ih =>
    rw [Nat.succ_mul] at hi
    rw [MoveStream.read, MoveStream.read, ih (by omega) (by omega)]
    exact congrArg (fun row => row :: MoveStream.read r.source n (j+n) count)
      (funext fun i => h.high _ (by omega) (by omega))

/-- Optional conversion from the direct law in the physical worker memory.
No condition on the hot array is needed. -/
theorem Start.directLaw (h : Start P r body pc F inc a) (q : Grid.Width)
    (lo : 265 ≤ (r.source 224).toNat)
    (hi : (r.source 224).toNat + (r.source 127).toNat*n ≤ r.floor) :
    GridArgs.directCall r.B r.t RecPlan.fair a.mem (GridSolve.decode q) =
      RoundImage.directLaw r q := by
  unfold RoundImage.directLaw GridArgs.directCall GridArgs.coldRows
  rw [h.fixed 121 (by unfold RoundImage.fixed; decide),
    h.fixed 124 (by unfold RoundImage.fixed; decide),
    h.fixed 126 (by unfold RoundImage.fixed; decide),
    h.fixed 224 (by unfold RoundImage.fixed; decide),
    h.fixed 127 (by unfold RoundImage.fixed; decide), h.moves lo hi]

/-- The paired call uses the original unreduced label multiplier and hot
movement rows even after any number of earlier successful returns. -/
theorem Start.pairLaw (h : Start P r body pc F inc a) (u q : Grid.Width)
    (lo : 265 ≤ (r.source 224).toNat)
    (hi : (r.source 224).toNat + (r.source 105).toNat*n ≤ r.floor) :
    GridArgs.hotTrial r.B r.t RecPlan.fair a.mem r.search
      (GridArgs.margin a.mem (GridSolve.decode u)) (GridSolve.decode q) =
      RoundImage.pairLaw r u q := by
  simp only [RoundImage.pairLaw, GridArgs.hotTrial, GridArgs.hotCall,
    GridArgs.hotRows, GridArgs.margin,
    h.fixed 120 (by unfold RoundImage.fixed; decide),
    h.fixed 122 (by unfold RoundImage.fixed; decide),
    h.fixed 123 (by unfold RoundImage.fixed; decide),
    h.fixed 126 (by unfold RoundImage.fixed; decide),
    h.fixed 224 (by unfold RoundImage.fixed; decide),
    h.fixed 105 (by unfold RoundImage.fixed; decide), h.moves lo hi]

/-- Scratch, old argument ports, counters and the old score triple are
irrelevant to the fixed part of the clock, even at arbitrary signed widths. -/
theorem source_congr {v u : Memory} (parent : v 257 = u 257)
    (words : ∀ i, RoundImage.fixed i → v i = u i) : sourceWidth v = sourceWidth u := by
  apply le_antisymm
  · obtain ⟨link, rest⟩ := source_le.mp (le_refl (sourceWidth u))
    exact source_le.mpr ⟨by rw [parent]; exact link,
      fun i hi => by rw [words i hi]; exact rest i hi⟩
  · obtain ⟨link, rest⟩ := source_le.mp (le_refl (sourceWidth v))
    exact source_le.mpr ⟨by rw [← parent]; exact link,
      fun i hi => by rw [← words i hi]; exact rest i hi⟩

#print axioms allocate
#print axioms Output.score
#print axioms output_of_returned
#print axioms Start.moves
#print axioms Start.directLaw
#print axioms Start.pairLaw
#print axioms source_congr

end CVPRelease.RoundStack
