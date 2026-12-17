import ExactCVP.ReleaseOutStreamCapacity

/-!
# Degenerate arrays and boundary executions

These theorems run the same fragments on arbitrary initial memory. No
empty-array branch reads a source word. The first legal address is 258.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {m : Memory} {H : Program} {s : State} {a p n : ℕ}

/-- The empty list still overwrites the old header, and preserves the very
next cell. An empty array may even have its base inside the destination. -/
theorem stream_nil (srcLow : 257 < a) (dstLow : 257 < p)
    (srcHi : a ≤ w.hi) (dstHi : p+1 ≤ w.hi)
    (base : m 202 = (a : ℤ)) (count : m 203 = 0) (dest : m 204 = (p : ℤ)) :
    Runs w stream m 11 (writes p 1) (fun u => Complete m a p 0 [] u ∧
      u p = 0 ∧ u (p+1) = m (p+1) ∧ u 201 = ((p+1 : ℕ) : ℤ) ∧ u ctl = 1) := by
  have layout : Layout w false a p 0 0 := ⟨srcLow, dstLow, srcHi, dstHi, by simp⟩
  have input : Input m a p [] := ⟨base, count, dest, wordsAt_nil m a⟩
  have empty : Widths [] 0 := by simp [Widths]
  apply (stream_runs layout input empty (Nat.zero_le _)).result
  exact fun _ _ out => ⟨out, out.header, out.toResult.unused _ le_rfl, out.cursor, out.control⟩

/-- Success at rank zero writes the two physical words 1 and 2. -/
theorem answer_zero (x : Spec.Coeff 0) (srcLow : 257 < a) (dstLow : 257 < p)
    (srcHi : a ≤ w.hi) (dstHi : p+2 ≤ w.hi)
    (base : m 202 = (a : ℤ)) (count : m 203 = 0) (dest : m 204 = (p : ℤ)) :
    Runs w answer m 14 (writes p 2) (fun u => Complete m a p 0 (Spec.answer x) u ∧
      u p = 1 ∧ u (p+1) = 2 ∧ u (p+2) = m (p+2) ∧ u 201 = ((p+2 : ℕ) : ℤ) ∧ u ctl = 1) := by
  have layout : Layout w true a p 0 0 := ⟨srcLow, dstLow, srcHi, dstHi, by simp⟩
  have run := answer_runs x layout base count dest (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (Nat.zero_le _)
  rw [Wire.answer_zero] at run ⊢
  apply run.result
  exact fun _ _ out => ⟨out, out.header, out.tags ⟨0, by decide⟩,
    out.toResult.unused _ le_rfl, out.cursor, out.control⟩

theorem encode_zeros (n : ℕ) :
    encode (List.replicate n (0 : ℤ)) = List.replicate (2*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.mul_succ, List.replicate_succ, List.replicate_succ]
    change (Signed.ofInt 0).wire ++ encode (List.replicate n (0 : ℤ)) = _
    rw [ih, show (Signed.ofInt 0).wire = [false,false] by simp [Signed.ofInt, Signed.wire]]
    rfl

/-- With k = 0 each load is still performed. Both false tags of each
zero field consume real capacity. The upper bound on fuel is attained. -/
theorem zero_width (layout : Layout w false a p n 0) (base : m 202 = (a : ℤ))
    (count : m 203 = (n : ℤ)) (dest : m 204 = (p : ℤ))
    (data : WordsAt m a (List.replicate n (0 : ℤ))) :
    ∃ u, Trace w (writes p (1+2*n)) stream m u (11+n*26) ∧
      Complete m a p n (List.replicate (2*n) false) u ∧
      u p = ((2*n : ℕ) : ℤ) ∧ u (p+1+2*n) = m (p+1+2*n) := by
  have input : Input m a p (List.replicate n 0) :=
    ⟨base, by rwa [List.length_replicate], dest, data⟩
  have wide : Widths (List.replicate n 0) 0 := by
    intro z hz
    have eq := (List.mem_replicate.mp hz).2
    subst z
    exact Nat.zero_le _
  have ll : Layout w false a p (List.replicate n (0 : ℤ)).length 0 := by
    rwa [List.length_replicate]
  obtain ⟨u, path, out⟩ := encoder_trace ll input wide (Nat.zero_le _)
  have msg : message false (List.replicate n 0) = List.replicate (2*n) false := encode_zeros _
  have exactTime : cost false (List.replicate n 0) = 11+n*26 := by
    have eq := cost_eq false (List.replicate n 0)
    rw [encode_zeros, List.length_replicate, List.length_replicate,
      show (lead false).length = 0 from rfl] at eq
    omega
  rw [msg, List.length_replicate, exactTime] at path
  rw [msg, List.length_replicate] at out
  refine ⟨u, path, out, ?_, out.toResult.unused _ ?_⟩
  · simpa only [List.length_replicate] using out.header
  · rw [List.length_replicate]

/-- Field order, digit order and negative sign are all visible in this example. -/
theorem mixed_bits : encode [0,-1,2] =
    [false,false, true,false,true,true, true,true,false,true,false,false] := by
  decide

theorem mixed_widths : Widths [0,-1,2] 2 := by
  simp only [widths_cons]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [Widths]

/-- Source immediately below the destination. Six words of the reservation
are untouched on every supported prefix, even with arbitrary old values. -/
theorem mixed_placed (base : s.mem 202 = 258) (count : s.mem 203 = 3)
    (dest : s.mem 204 = 261) (data : WordsAt s.mem 258 [0,-1,2])
    (live : s.halted = false) (here : At H s.pc (code stream s.pc)) :
    ∃ u, run H 134 s = PMF.pure u ∧ u.halted = false ∧ u.pc = s.pc+51 ∧
      WordsAt u.mem 261 [12, 1,1, 2,1,2,2, 2,2,1,2,1,1] ∧
      u.mem 201 = 274 ∧ u.mem 205 = 261 ∧ u.mem 206 = 0 ∧ u.mem 256 = 1 ∧
      ∀ i ≤ 134, ∀ v ∈ (run H i s).support, ∀ b : ℕ, 274 ≤ b → b < 280 → v.mem b = s.mem b := by
  let win : Window := ⟨258,280,2,by decide⟩
  have layout : Layout win false 258 261 3 2 :=
    Layout.of_apart (by decide) (by decide) (by decide) (by decide) (.inl le_rfl)
  have input : Input s.mem 258 261 [0,-1,2] := ⟨base, count, dest, data⟩
  obtain ⟨u, h, done, _⟩ := stream_placed layout input mixed_widths le_rfl live here
  have words := h.result.words
  have cur := h.result.cursor
  rw [mixed_bits] at words cur
  have exactTime : cost false [0,-1,2] = 134 := by decide
  rw [exactTime] at h
  refine ⟨u, h.run_eq, h.live, h.pc, words, cur, done.ptr, done.count, done.control, ?_⟩
  intro i hi v hv b lo _
  have fr := h.frame_at hi hv
  rw [mixed_bits] at fr
  apply fr
  rw [mem_writes, mem_scratch]
  change ¬ (_ ∨ 261 ≤ b ∧ b < 274)
  omega

/-- The source begins exactly after the success reservation in this direction.
The marker precedes the zero, negative and positive fields, in that order. -/
theorem mixed_answer (base : m 202 = 278) (count : m 203 = 3) (dest : m 204 = 258)
    (data : WordsAt m 278 [0,-1,2]) :
    Runs (window true 278 258 3 2) answer m 137 (writes 258 14)
      (fun u => WordsAt u 258 [13, 2, 1,1, 2,1,2,2, 2,2,1,2,1,1] ∧
        WordsAt u 278 [0,-1,2] ∧ u 201 = 272 ∧ ∀ i : ℕ, 272 ≤ i → u i = m i) := by
  have layout : Layout (window true 278 258 3 2) true 278 258 3 2 :=
    layout_window (by decide) (by decide) (apart_disjoint (.inr le_rfl))
  have input : Input m 278 258 [0,-1,2] := ⟨base, count, dest, data⟩
  have h := encoder_runs_exact layout input mixed_widths le_rfl
  have msg : message true [0,-1,2] =
      [true, false,false, true,false,true,true, true,true,false,true,false,false] :=
    congrArg (true :: ·) mixed_bits
  rw [msg, show cost true [0,-1,2] = 137 by decide] at h
  apply h.result
  intro u _ out
  have saved := out.toResult
  rw [← msg] at saved
  exact ⟨out.toResult.words, (saved.input_of_layout layout mixed_widths input).data,
    out.cursor, out.toResult.unused⟩

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.stream_nil
#print axioms CVPRelease.OutStream.answer_zero
#print axioms CVPRelease.OutStream.zero_width
#print axioms CVPRelease.OutStream.mixed_placed
#print axioms CVPRelease.OutStream.mixed_answer
