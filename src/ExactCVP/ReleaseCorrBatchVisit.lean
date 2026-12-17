import ExactCVP.ReleaseCorrBatchCall

/-! # One whole visit at the fixed body address -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State bits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length)
open LinftySVP.Layered.Main (ctl lowered)
open Edge (RowAt)
open Spec (Coeff)

variable {m n p q a b k : ℕ} {d : Params m n} {P : Program} {s z : State} {x : Coeff n}

abbrev Params.out (d : Params m n) (x : Coeff n) := (d.result x).toList
abbrev Params.taken (d : Params m n) (x : Coeff n) := (d.out x).length

theorem Params.at_most_one (d : Params m n) (x : Coeff n) : d.taken x ≤ 1 := by
  unfold taken out
  cases d.result x <;> simp

theorem body_parts (code : At P d.site (body d.site)) :
    At P d.site (fragment ctl (lowered loadText) d.site) ∧
    At P d.callPC (Correction.caller d.callPC) ∧
    At P (d.callPC+132) (fragment ctl (lowered emitText) (d.callPC+132)) := by
  have middle := code.left.right
  have last := code.right
  rw [fragment_length, load_size] at middle
  rw [List.length_append, fragment_length, load_size, Correction.caller_length] at last
  exact ⟨code.left.left, middle, last⟩

/-- The intermediate states and clocks expose the precise call order.
In particular the emit fragment starts in the very state returned by
the correction caller. -/
structure Visit (d : Params m n) (P : Program) (p q a b : ℕ) (x : Coeff n)
    (s z : State) (k : ℕ) : Prop extends
    Segment d P s z k d.bodySteps d.bodyTime (d.footprint q (d.taken x*n)) where
  entry : s.pc = d.site
  pc : z.pc = d.site+165
  before : Cursors p (b+1) q a s.mem
  input : RowAt s.mem p x
  after : Cursors (p+n) b (q+d.taken x*n) (a+d.taken x) z.mem
  output : Rows z.mem q (d.out x)
  ready : d.ready (d.terminal x) z.mem
  capacity : z.mem 28 = ↑d.cap
  parts : ∃ i u j v f, k = i+j+f ∧
    Placed d P s u i (loadTicks n) loadText (loadSet d.cp n) ∧
    Invocation d P x u v j ∧
    Placed d P v z f (emitTicks n) emitText (emitSet q (d.taken x*n))

/-- No admissibility condition on the incoming point, and no reset of
the score array, candidates, fuel word, spill, or copy temporaries. -/
theorem one_root (code : At P d.site (body d.site)) (entry : s.pc = d.site)
    (live : s.halted = false) (r : d.resident s.mem)
    (cur : Cursors p (b+1) q a s.mem) (counts : a+(b+1) ≤ d.N)
    (buf : Buffers d.base p q (b+1) n) (row : RowAt s.mem p x)
    (hx : ∀ i, bits (x i) ≤ d.v) (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v) :
    ∃ k z, Visit d P p q a b x s z k := by
  obtain ⟨loadAt, callAt, emitAt⟩ := body_parts code
  obtain ⟨_, old⟩ := r.ready
  have src := old.input.source
  have endIn := buf.inputEnd
  have endOut := buf.outputEnd
  rw [Nat.succ_mul] at endIn endOut
  have high := r.high
  have lowerBound := r.lower
  have lay := d.window_end
  have load := load_runs cur src.header.cols src.pointAddr buf.input (by omega)
    lay (d.window_rows (by omega)) row (fun i => (hx i).trans d.window_root)
  have placed : At P s.pc (fragment ctl (lowered loadText) s.pc) := entry.symm ▸ loadAt
  obtain ⟨i, u, fetch, cu, copied⟩ := place_text (d := d) live placed
    (by rw [entry, load_size]; unfold Params.site Params.limit; omega)
    load (by unfold loadTicks copyTicks; omega)
  obtain ⟨loaded, fuel⟩ := r.loaded fetch.frame copied
  have pc : u.pc = d.callPC := by rw [fetch.pc, entry, load_size]
  obtain ⟨j, v, call⟩ := invoke fetch.live pc callAt loaded fuel r.spill hx hu
  have cv := call.cursors high cu (y := v) le_rfl (by rw [call.law]; simp)
  have pay := call.emit cv buf.output (by omega) (by omega) hx hu
  have pc' : v.pc = d.callPC+132 := by rw [call.pc, pc]
  have placed' : At P v.pc (fragment ctl (lowered emitText) v.pc) := pc'.symm ▸ emitAt
  obtain ⟨f, z, emit, cz, out⟩ := place_text (d := d) call.live placed'
    (by rw [pc', emit_size]; unfold Params.callPC Params.site Params.limit; omega)
    pay (by unfold emitTicks copyTicks; omega)
  have path := ((fetch.toSegment.enlarge (d.load_subset q (d.taken x*n))).join
    (call.segment.enlarge (d.call_subset q (d.taken x*n)))).join
      (emit.toSegment.enlarge (d.emit_subset q (d.taken x*n)))
  have take : d.taken x*n ≤ n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (d.at_most_one x)
  have low := buf.output
  have preserved (i : ℕ) (hi : i ≤ 28 ∨ d.base ≤ i) : z.mem i = v.mem i := by
    apply emit.frame
    rw [mem_emitSet]
    change ¬((((108 ≤ i ∧ i < 112) ∨ i = 256) ∨ q ≤ i ∧ i < q+d.taken x*n) ∨
      ((106 ≤ i ∧ i < 108) ∨ i = 112))
    omega
  have next := keep_ready call.next (fun i _ hi => preserved i (.inl (by omega)))
    (fun i hi => preserved i (.inr hi))
  exact ⟨_, z, path, entry, by rw [emit.pc, pc', emit_size],
    cur, row, cz, out, next, (preserved 28 (.inl le_rfl)).trans call.permanent,
    i, u, j, v, f, rfl, fetch, call, emit⟩

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.one_root
