import ExactCVP.ReleaseCenterRAMTape

/-!
# Sampling one coordinate at its actual reached state

The reservation width w need only bound the squared widths. The larger
center budget is used for arithmetic, never for reserving tape chunks.
The returned integer satisfies the smaller bound used for future rows.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

open SamplingABI (tapeSize blockSize tape_eq)
open ScalarBounds (ratBits)

open IntegerReverse (before program tapeBits takeBits)
open ScalarBounds (tapeBound)
open CVP.BinaryFiber CVPBase RationalChart

section Flat

variable {k p w B src : ℕ} {q : Fin k → ℚ} {c : Fin k → (Fin k → ℤ) → ℚ}
  {tape : Scalar.Tape (tapeBits k w p)} {i : Fin k} {mem : Memory}

/-- The tape prefix read by the call on the actual state. -/
def chunkInput (w p : ℕ) (q : Fin k → ℚ) (c : Fin k → (Fin k → ℤ) → ℚ)
    (tape : Scalar.Tape (tapeBits k w p)) (i : Fin k) :=
  let a := c i (before i (program w p q c tape))
  takeBits (tapeSize (q i) a p) (Scalar.chunk (w := tapeBound w p) tape i)

/-- The register equations for the selected coordinate on one full tape. -/
structure Coordinate (w p src B : ℕ) (q : Fin k → ℚ) (c : Fin k → (Fin k → ℤ) → ℚ)
    (tape : Scalar.Tape (tapeBits k w p)) (i : Fin k) (mem : Memory) : Prop where
  center : Output (c i (before i (program w p q c tape))) B mem
  value : mem 244 = program w p q c tape i
  attempts : mem 246 = (IntegerReverse.trials p (q i) (c i (before i (program w p q c tape)))
    (Scalar.chunk (w := tapeBound w p) tape i) : ℤ)
  cursor : mem 225 = ((chunkBase src w p i + IntegerReverse.usage w p q c tape i : ℕ) : ℤ)
  tags : Pilot.B.Tagged mem src (List.ofFn tape)

theorem Sample.coordinate {hq : 0 < q i} {u : Memory}
    (s : Sample hq (chunkBase src w p i) B (chunkInput w p q c tape i) u)
    (fr : SameOutside callWrites mem u) (high : 257 < src)
    (tags : Pilot.B.Tagged mem src (List.ofFn tape)) :
    Coordinate w p src B q c tape i u := by
  obtain ⟨val, count, cursor⟩ := Sample.reverse
    (x := Scalar.chunk (w := tapeBound w p) tape i) s
  exact ⟨s.center, val.trans (IntegerReverse.program_apply w p q c tape i).symm,
    count, cursor, fun j => (call_preserved fr _ (by omega) (by omega)).trans (tags j)⟩

end Flat

variable {d r m k J H Y p row vec src w : ℕ} {W : Window} {mem : Memory}
  {A : Spec.Basis m (15*d+r)} {M : Maps (15*d) r} {Q : ℚ}
  {hk : k ≤ 15*d+r} {t : Fin m → ℚ} {y : Fin (15*d+r-k) → ℤ}
  {i : Fin k} {tape : Scalar.Tape (tapeBits k w p)}

/-- Data the caller supplies at coordinate i. The tape is tagged in full,
and every coefficient is a word of the genuine later row. -/
structure Ready (W : Window) (mem : Memory) (row vec src w p H Y : ℕ)
    (A : Spec.Basis m (15*d+r)) (M : Maps (15*d) r) (J : ℕ) (hk : k ≤ 15*d+r)
    (t : Fin m → ℚ) (Q : ℚ) (y : Fin (15*d+r-k) → ℤ)
    (tape : Scalar.Tape (tapeBits k w p)) (i : Fin k) : Prop where
  fields : Fields (levelMatrix A M J) hk t (levelWidthSq A M J hk Q) H
  suffixBits : ∀ j, (y j).natAbs.size ≤ Y
  precision : 1 ≤ p
  reservation : ∀ j, ratBits (levelWidthSq A M J hk Q j) ≤ w
  layout : Layout W row vec (15*d+r)
  data : LevelResident mem row vec A M J hk t y i
    (before i (program w p (levelWidthSq A M J hk Q) (levelCenter A M J hk t y) tape))
  controls : Controls mem (levelWidthSq A M J hk Q i) p (chunkBase src w p i)
  high : 257 < src
  tags : Pilot.B.Tagged mem src (List.ofFn tape)
  room : src + tapeBits k w p ≤ W.hi
  wide : ScalarLoop.width (Y + centerGrowth (15*d+r) H p + p) ≤ W.width

theorem Ready.start (h : Ready W mem row vec src w p H Y A M J hk t Q y tape i) :
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    let a := c i (before i (program w p q c tape))
    let B := Y + centerGrowth (15*d+r) H p
    Runs W text mem (levelTicks (15*d+r) H Y p) writes (Output a B) ∧
      CallArgs W mem (q i) a p (chunkBase src w p i) B (chunkInput w p q c tape i) := by
  intro q c a B
  have reach := (IntegerReverse.reachable_iff h.fields.positive h.reservation h.precision
    c i (before i (program w p q c tape))).mpr ⟨tape, rfl⟩
  exact ⟨level_runs h.fields h.suffixBits h.precision reach h.layout
    ((scalar_wide _ _).trans h.wide) h.data,
    chunk_args i (h.fields.positive i) h.precision (h.reservation i)
      ((h.fields.reservation i).trans (field_le_center ..))
      h.controls h.high h.tags h.room h.wide⟩

/-- At the actual reached state the larger center width is unnecessary
for storing the integer to be used in the next step. -/
theorem program_call (h : Ready W mem row vec src w p H Y A M J hk t Q y tape i) :
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    let B := Y + centerGrowth (15*d+r) H p
    Runs W callText mem (callTicks (levelTicks (15*d+r) H Y p) B p) callWrites (fun u =>
      Coordinate w p src B q c tape i u ∧ bits (u 244) ≤ Y + outputGrowth (15*d+r) H p) := by
  intro q c B
  apply (call_runs h.start.1 h.start.2).result
  intro u fr s
  have res := s.coordinate fr h.high h.tags
  refine ⟨res, ?_⟩
  rw [res.value]
  exact output_size_of_reservation h.fields h.suffixBits h.precision h.reservation tape i

theorem program_placed {s : State}
    (h : Ready W s.mem row vec src w p H Y A M J hk t Q y tape i) (live : s.halted = false) :
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    let B := Y + centerGrowth (15*d+r) H p
    ∃ mid z j l, ∀ P, At P s.pc (fragment ctl (lowered callText) s.pc) →
      ∀ L, s.pc+348 ≤ L →
      CallExecution W L P s mid z (h.fields.positive i) (chunkBase src w p i)
        (levelTicks (15*d+r) H Y p) B (chunkInput w p q c tape i) j l ∧
      Coordinate w p src B q c tape i z.mem ∧
      bits (z.mem 244) ≤ Y + outputGrowth (15*d+r) H p := by
  intro q c B
  obtain ⟨mid, z, j, l, place⟩ := call_placed h.start.1 h.start.2 live
  refine ⟨mid, z, j, l, fun P code L limit => ?_⟩
  have e := place P code L limit
  have res := e.sample.coordinate e.frame h.high h.tags
  refine ⟨e, res, ?_⟩
  rw [res.value]
  exact output_size_of_reservation h.fields h.suffixBits h.precision h.reservation tape i

#print axioms chunkInput
#print axioms program_call
#print axioms program_placed

end CVPRelease.CenterRAM

