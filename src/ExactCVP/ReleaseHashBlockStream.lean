import ExactCVP.ReleaseHashBlockRuns

/-! # Handoff to the physical integer-list encoder

The general interface covers arbitrary signed tests with the same data
allowance as generation. The seven standard tests also support the smaller
public ZWT width. The wire buffer is only required by the continuation.
-/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N}
  {W : Window} {m u : Memory}

/-- The exact list which occurs in the ABI. -/
def fields {P : ℕ} (q : Walk.Query P) := OutStream.zwtFields q.1 q.2.1 q.2.2

theorem fields_length (q : Walk.Query P) : (fields q).length = OutStream.zwtCount P :=
  OutStream.zwt_length ..

theorem rows_widths {A : Spec.Edge P} (h : ∀ i j, bits (A i j) ≤ B) :
    OutStream.Widths (Spec.rows A) B := by
  intro z hz
  obtain ⟨i,j,rfl⟩ := Wire.mem_rows.mp hz
  exact h i j

/-- Even a test outside the seven canonical choices has a bounded list
of output fields. This bound does not require legality of the query. -/
theorem fields_widths (hN : 0 < N) (hp : 2 ≤ P) (hd : 0 < D)
    (h : Widths x P D r l target rhs B) :
    OutStream.Widths (fields (input hN x P D r l target rhs)) (width B) := by
  have pos : 0 < blocks P * (D : ℤ) :=
    Int.mul_pos (by have := blocks_ge hp; omega) (by omega)
  have header : OutStream.Widths [(P : ℤ)] (width B) := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact h.side.trans (by unfold width; omega)
  have hashed (z : ℤ) : bits (high (blocks P) D r z) ≤ 11*B :=
    (div_bits ..).trans ((mod_bits _ pos).trans (modulus_bits h.side h.denom))
  refine OutStream.widths_append (OutStream.widths_append
    (OutStream.widths_append header (rows_widths ?_)) (rows_widths ?_)) (rows_widths ?_)
  · intro i j
    exact bits_sub_bound _ _ (hashed (firstEdge x l target (duplicate hN i) (duplicate hN j)))
      (h.test.trans (by omega))
  · intro i j
    exact (hashed (secondEdge x l (duplicate hN i) (duplicate hN j))).trans (Nat.le_succ _)
  · intro i j
    exact (hashed (thirdEdge x l (duplicate hN j) (duplicate hN i))).trans (Nat.le_succ _)

/-- The next text can start directly on return. Only the caller's stream
layout and the original wire pointer in 204 are needed. -/
def StreamReady (W : Window) (m : Memory) (dst k : ℕ) (q : Walk.Query P) : Prop :=
  ∀ wire : ℕ, m 204 = (wire : ℤ) →
    OutStream.Layout W false dst wire (OutStream.zwtCount P) k →
    Runs W OutStream.stream m (OutStream.ticks false (OutStream.zwtCount P) k)
      (OutStream.writes wire (1+(Spec.zwtBits q.1 q.2.1 q.2.2).length))
      (OutStream.Complete m dst wire (OutStream.zwtCount P) (Spec.zwtBits q.1 q.2.1 q.2.2))

theorem stream_ready {q : Walk.Query P} (f : BlockABI.Fields m dst q)
    (bound : OutStream.Widths (fields q) B) (hw : B ≤ W.width) : StreamReady W m dst B q :=
  fun _ dest layout => OutStream.resident_runs (fields_length q) layout
    f.base f.count dest f.data bound hw

/-- Direct use of the public ZWT encoder under its own bounded-edge contract. -/
theorem zwt_ready {q : Walk.Query P} (f : BlockABI.Fields m dst q)
    (valid : Walk.Valid q) (hw : OutStream.zwtWidth P ≤ W.width) :
    StreamReady W m dst (OutStream.zwtWidth P) q :=
  fun _ dest layout => OutStream.zwt_runs q.1 q.2.1 q.2.2 valid.2.1 valid.2.2.1 valid.2.2.2
    layout f.base f.count dest f.data hw

/-- Both continuation contracts on the very same returned memory.
Generation never reads or writes through the pointer at 204. -/
theorem program_stream_runs (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    let q := input hN x P D r l target rhs
    Runs W program m (ticks P) (writes dst P) (fun u =>
      BlockABI.Fields u dst q ∧ u 204 = m 204 ∧
      StreamReady W u dst (width B) q ∧
      (rhs ∈ targets (blocks P) → StreamReady W u dst (OutStream.zwtWidth P) q)) := by
  have side := h.side
  have w : OutStream.zwtWidth P ≤ W.width := by
    unfold width at hw
    unfold OutStream.zwtWidth
    omega
  apply (program_runs hN hp fit hd enc req lay h hw).result
  intro v fr done
  exact ⟨done.fields, (preserved fr lay.dstLow).1,
    stream_ready done.fields (fields_widths hN hp hd h) hw,
    fun test => zwt_ready done.fields (Walk.input_valid hN x hp hd r l target test) w⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.fields_widths
#print axioms CVPRelease.HashBlock.zwt_ready
#print axioms CVPRelease.HashBlock.program_stream_runs
