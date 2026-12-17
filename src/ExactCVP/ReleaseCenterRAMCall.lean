import ExactCVP.ReleaseCenterRAMLevel

/-!
# Center followed immediately by the resident-tape scalar sampler

The caller gathers the row and coordinates and sets only the width,
precision and tape cursor. The sampler consumes the center registers
directly. Its own writes include 225 and the attempt registers 240–247.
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

/-- There is no intervening move, allocation or call instruction. -/
def callText : Text := .seq text ScalarLoop.text
def callWrites : Finset ℕ := writes ∪ ScalarLoop.writes
def callTicks (cost w p : ℕ) := cost + ScalarLoop.polynomial w p

theorem call_clean : coinFree (lowered callText) = true :=
  coinFree_seq text_clean ScalarLoop.text_clean

theorem call_size : (lowered callText).size = 348 := by
  change (lowered text).size + (lowered ScalarLoop.text).size = _
  rw [text_size, ScalarLoop.text_size]

theorem call_allowed :
    callWrites ⊆ rg 20 80 ∪ rg 200 20 ∪ {222, 223} ∪ rg 225 23 ∪ {256} := by
  intro j hj
  simp only [callWrites, Finset.mem_union, mem_writes, ScalarLoop.mem_writes] at hj
  simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Squared width and precision already resident. The two center
registers are deliberately absent from this input contract. -/
structure Controls (m : Memory) (q : ℚ) (p src : ℕ) : Prop where
  num : m 220 = q.num
  den : m 221 = (q.den : ℤ)
  precision : m 224 = (p : ℤ)
  cursor : m 225 = (src : ℤ)

structure CallArgs (W : Window) (m : Memory) (q c : ℚ) (p src w : ℕ)
    (tape : Scalar.Tape (tapeSize q c p)) : Prop where
  controls : Controls m q p src
  positive : 0 < q
  prec : 1 ≤ p
  size : ratBits q ≤ w
  high : 257 < src
  tags : Pilot.B.Tagged m src (List.ofFn tape)
  room : src + tapeSize q c p ≤ W.hi
  wide : ScalarLoop.width (w+p) ≤ W.width

structure Sample {q c : ℚ} {p : ℕ} (hq : 0 < q) (src w : ℕ)
    (tape : Scalar.Tape (tapeSize q c p)) (m : Memory) : Prop where
  center : Output c w m
  result : ScalarLoop.Result hq src tape m
  size : bits (m 244) ≤ w+p+5

section General

variable {W : Window} {m u : Memory} {q c : ℚ} {p src w cost : ℕ}
    {tape : Scalar.Tape (tapeSize q c p)}

theorem call_preserved (fr : SameOutside callWrites m u) (i : ℕ)
    (hi : 248 ≤ i) (ne : i ≠ 256) : u i = m i := by
  apply fr
  intro h
  have := call_allowed h
  simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem scalar_wide (w p : ℕ) : w ≤ ScalarLoop.width (w+p) := by
  have := ScalarLoop.setup_le w p
  unfold Setup.wordBound at this
  omega

theorem CallArgs.ready (args : CallArgs W m q c p src w tape)
    (fr : SameOutside writes m u) (out : Output c w u) :
    ScalarLoop.Bounds W q c w p src ∧ SamplingABI.Input u q c p ∧ u 225 = (src : ℤ) ∧
      Pilot.B.Tagged u src (List.ofFn tape) := by
  have h := args.controls
  have high := args.high
  exact ⟨⟨args.positive, args.prec, args.size, out.size, high, args.room, args.wide⟩,
    out.input fr h.num h.den h.precision,
    (protected_cells fr 225 (by decide)).trans h.cursor,
    fun j => (protected_cells fr (src+j.val) (by omega)).trans (args.tags j)⟩

theorem Sample.of_result {hq : 0 < q} (r : ScalarLoop.Result hq src tape m)
    (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) :
    Sample hq src w tape m := by
  have h := (fits_iff.mpr hc).size
  refine ⟨⟨r.header.cnum, r.header.cden, ?_, ?_⟩, r, r.scalar_bits hp hw hc⟩
  · rw [r.header.cnum]
    exact h.1
  · rw [r.header.cden]
    exact h.2

theorem call_runs (start : Runs W text m cost writes (Output c w))
    (args : CallArgs W m q c p src w tape) :
    Runs W callText m (callTicks cost w p) callWrites (Sample args.positive src w tape) := by
  apply start.seq
  intro u fr out
  obtain ⟨b, input, base, tags⟩ := args.ready fr out
  exact (ScalarLoop.runs_of_bounds b input base tags).mono (Finset.Subset.refl _)
    (ScalarLoop.ticks_le c args.positive args.size args.prec)
    (fun _ _ res => Sample.of_result res args.prec args.size out.size)

end General

open CVP.BinaryFiber CVPBase RationalChart
open IntegerReverse (Reachable before program tapeBits)
open ScalarBounds (ratBits tapeBound)

variable {d r m k J H Y p row vec : ℕ} {W : Window} {mem : Memory}
  {A : Spec.Basis m (15*d+r)} {M : Maps (15*d) r}
  {hk : k ≤ 15*d+r} {t : Fin m → ℚ} {y : Fin (15*d+r-k) → ℤ}
  {q : Fin k → ℚ} {i : Fin k} {v : Fin k → ℤ}

variable {Q : ℚ} {src : ℕ}

/-- The squared width is the one at the selected level. No separately
supplied center bound or external reachability oracle is needed by the text. -/
theorem level_call
    (h : Fields (levelMatrix A M J) hk t (levelWidthSq A M J hk Q) H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (hv : Reachable p (levelWidthSq A M J hk Q) (levelCenter A M J hk t y) i v)
    (loc : Layout W row vec (15*d+r))
    (data : LevelResident mem row vec A M J hk t y i v)
    (ctrl : Controls mem (levelWidthSq A M J hk Q i) p src)
    (high : 257 < src)
    (bitsIn : Scalar.Tape (tapeSize (levelWidthSq A M J hk Q i) (levelCenter A M J hk t y i v) p))
    (tags : Pilot.B.Tagged mem src (List.ofFn bitsIn))
    (room : src + tapeSize (levelWidthSq A M J hk Q i) (levelCenter A M J hk t y i v) p ≤ W.hi)
    (wide : ScalarLoop.width (Y + centerGrowth (15*d+r) H p + p) ≤ W.width) :
    let B := Y + centerGrowth (15*d+r) H p
    Runs W callText mem (callTicks (levelTicks (15*d+r) H Y p) B p) callWrites
      (Sample (h.positive i) src B bitsIn) := by
  have start := level_runs h hy hp hv loc ((scalar_wide _ _).trans wide) data
  exact call_runs start ⟨ctrl, h.positive i, hp, (h.reservation i).trans (field_le_center ..),
    high, tags, room, wide⟩

#print axioms callText
#print axioms callTicks
#print axioms call_runs
#print axioms level_call

end CVPRelease.CenterRAM

