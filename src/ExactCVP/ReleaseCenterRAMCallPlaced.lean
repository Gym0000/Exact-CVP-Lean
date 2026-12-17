import ExactCVP.ReleaseCenterRAMCall

/-! # One charged path through the physical handoff to the scalar sampler -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)

open SamplingABI (tapeSize blockSize tape_eq)
open ScalarBounds (ratBits)

/-- Both price sums use the actual states of the same host. The middle
state is exactly the return from the center and entry to ScalarLoop. -/
structure CallExecution (W : Window) (L : ℕ) (P : Program) (s mid z : State)
    {q c : ℚ} {p : ℕ} (hq : 0 < q) (src cost w : ℕ) (tape : Scalar.Tape (tapeSize q c p))
    (j k : ℕ) : Prop where
  center : Output c w mid.mem
  input : SamplingABI.Input mid.mem q c p
  cursor : mid.mem 225 = (src : ℤ)
  midPC : mid.pc = s.pc + 76
  midLive : mid.halted = false
  first : Span W L P s mid j
  firstFrame : SameOutside writes s.mem mid.mem
  firstCost : ∃ states ops, PriceTrace P s mid j states ops ∧
    mid.time = s.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)
  second : ScalarLoop.Execution W L P mid z hq w src tape k
  sample : Sample hq src w tape z.mem
  pc : z.pc = s.pc + 348
  span : Span W L P s z (j+k)
  pre : PrefixIn callText s.mem (j+k) callWrites
  stores : WritePrefix P s (j+k) callWrites
  frame : SameOutside callWrites s.mem z.mem
  firstTicks : j ≤ cost
  count : j+k ≤ callTicks cost w p
  time : z.time ≤ s.time + W.unit L * callTicks cost w p
  peak : z.peak ≤ max s.peak (space s.mem + 17*((W.env 0).width+11) +
    38*(2*(W.env 272).width+11))

variable {W : Window} {P : Program} {s mid z : State} {q c : ℚ} {hq : 0 < q}
  {L src cost w p j k : ℕ} {tape : Scalar.Tape (tapeSize q c p)}

theorem CallExecution.continue_run (e : CallExecution W L P s mid z hq src cost w tape j k)
    (extra : ℕ) : run P (j+k+extra) s = run P extra z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem CallExecution.preserved (e : CallExecution W L P s mid z hq src cost w tape j k)
    (i : ℕ) (hi : i ≤ j+k) (v : State) (hv : v ∈ (run P i s).support) :
    ∀ a, 248 ≤ a → a ≠ 256 → v.mem a = s.mem a :=
  call_preserved (e.stores.frame i hi v hv)

theorem call_placed (start : Runs W text s.mem cost writes (Output c w))
    (args : CallArgs W s.mem q c p src w tape) (live : s.halted = false) :
    ∃ mid z j k, ∀ P, At P s.pc (fragment ctl (lowered callText) s.pc) →
      ∀ L, s.pc+348 ≤ L → CallExecution W L P s mid z args.positive src cost w tape j k := by
  obtain ⟨u, j, path, budget, out, frame, wr⟩ := start
  obtain ⟨mid, mem, pc, running, place⟩ := path s rfl
  subst u
  obtain ⟨b, input, base, tags⟩ := args.ready frame out
  obtain ⟨z, k, placeScalar⟩ := ScalarLoop.placed b input base tags (running live)
  refine ⟨mid, z, j, k, fun P code L limit => ?_⟩
  have secondAt : At P mid.pc (fragment ctl (lowered ScalarLoop.text) mid.pc) := pc ▸ code.second
  rw [text_size] at pc
  have first := place P live code.first L (by rw [text_size]; omega)
  have second := placeScalar P secondAt L (by omega)
  have data := local_prefix text_checked path live code.first
  have env : W.env 76 = W.env 0 := by
    have := b.room
    simp only [Window.env, max_eq_left (show 76 ≤ W.hi by omega), Nat.max_zero]
  rw [text_size, env] at data
  obtain ⟨states, ops, tr⟩ := data.trace first.run
  have size := prefix_space tr code.first data pc j le_rfl
  rw [tr.finish] at size
  have peak := peak_bound tr code.first data pc
  have span := first.join second.span
  have pre : PrefixIn callText s.mem (j+k) callWrites := prefixIn_seq path wr second.pre
  have count := Nat.add_le_add budget second.account.poly
  refine ⟨out, input, base, pc, running live, first, frame, ⟨states, ops, tr, tr.time⟩,
    second, Sample.of_result second.result args.prec args.size out.size,
    by rw [second.pc, pc, Nat.add_assoc], span, pre, pre P s rfl live code,
    frame_union_trans frame second.frame, budget, count,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _), ?_⟩
  exact second.peak.trans (max_le
    (peak.trans (max_le_max_left _ (Nat.le_add_right _ _)))
    ((Nat.add_le_add_right size _).trans (le_max_right ..)))

#print axioms call_placed

end CVPRelease.CenterRAM

