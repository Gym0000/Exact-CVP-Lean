import ExactCVP.ReleaseOutStreamLoop

/-! # Exact traces for the header and the entire payload -/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

/-- Both the caller interface and the loop's final control state. -/
structure Complete (m : Memory) (a p n : ℕ) (bs : List Bool) (u : Memory) : Prop
    extends Result m p bs u, Stopped (a+n) u

variable {w : Window} {m u : Memory} {a p n k : ℕ} {reply : Bool} {xs : List ℤ}
  {bs : List Bool}

theorem finish_result (lo : 257 < p) (hi : p+1+bs.length ≤ w.hi)
    (dest : m 204 = (p : ℤ)) (done : Stopped n m) (out : Writer.Emitted (p+1) bs m) :
    ∃ u, Trace w {209,p} (block finishOps) m u 3 ∧ u p = (bs.length : ℤ) ∧
      Writer.Emitted (p+1) bs u ∧ Stopped n u := by
  obtain ⟨u, path, len⟩ := finish_trace lo hi dest done.one out.cursor
  have keep (i : ℕ) (hi : i ≠ 209) (hp : i ≠ p) : u i = m i :=
    path.frame i (by simp [hi, hp])
  have keepReg (i : ℕ) (h : i < 209) := keep i (by omega) (by omega)
  refine ⟨u, path, len, ⟨?_, (keepReg _ (by decide)).trans out.cursor⟩, ?_⟩
  · apply Writer.tagged_congr out.tagged
    intro i h _
    exact keep i (by omega) (by omega)
  · exact ⟨(keepReg _ (by decide)).trans done.ptr, (keepReg _ (by decide)).trans done.count,
      (keepReg _ (by decide)).trans done.one,
      (keep 256 (by decide) (by omega)).trans done.control⟩

/-- Tight form of the trace. The two disjoint intervals need only include
the actual source and actual output. The program never reads their lengths
from a separate table. -/
theorem encoder_trace_exact (srcLow : 257 < a) (dstLow : 257 < p)
    (srcHi : a+xs.length ≤ w.hi) (dstHi : p+1+(message reply xs).length ≤ w.hi)
    (sep : Disjoint (rg a xs.length) (rg p (1+(message reply xs).length)))
    (input : Input m a p xs) (wide : Widths xs (w.env 0).width) :
    ∃ u, Trace w (writes p (1+(message reply xs).length)) (encoder reply) m u (cost reply xs) ∧
      Complete m a p xs.length (message reply xs) u := by
  let r := (lead reply).length
  let d := (encode xs).length
  let E := writes p (1+(message reply xs).length)
  have len : (message reply xs).length = r + d := List.length_append
  obtain ⟨b, setup, ptr, count, one, cur⟩ :=
    setup_trace dstLow (w := w) (by omega) (by omega) (by omega)
      input.base input.count input.dest
  obtain ⟨c, marked, status⟩ := mark_trace (reply := reply) (w := w)
    (show 257 < p+1 by omega) (by change p+1+r ≤ _; omega) one cur
  have markSub : ({209,201} ∪ rg (p+1) r : Finset ℕ) ⊆ E := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg] at hi
    rw [mem_writes, mem_scratch]
    omega
  have before : SameOutside E m c :=
    (setup.frame.mono (scratch_subset ..)).trans (marked.frame.mono markSub)
  have data := wordsAt_frame input.data before (protect_source srcLow sep)
  have saved (i : ℕ) (h : i ≠ 209) (h' : i ≠ 201) (hi : i ≤ 256) : c i = b i := by
    apply marked.frame
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  have active : Active a (p+1+r) xs.length c :=
    ⟨(saved 205 (by decide) (by decide) (by decide)).trans ptr, status.cursor,
      (saved 206 (by decide) (by decide) (by decide)).trans count,
      (saved 208 (by decide) (by decide) (by decide)).trans one⟩
  have sub : rg (p+1+r) d ⊆ rg p (1+(message reply xs).length) :=
    rg_subset (by omega) (by omega)
  obtain ⟨v, loop, payload, stopped⟩ := fields_trace srcLow (by omega) srcHi
    (show p+1+r+d ≤ w.hi by omega) (sep.mono_right sub) data wide active
  have full : Writer.Emitted (p+1) (message reply xs) v := by
    apply Writer.emitted_append _ payload
    apply Writer.tagged_congr status.tagged
    intro i h1 h2
    apply loop.frame
    rw [mem_writes, mem_scratch]
    change i < p+1+r at h2
    omega
  have loopSub : writes (p+1+r) d ⊆ E := writes_subset (by omega) (by omega)
  have preserved := before.trans (loop.frame.mono loopSub)
  have dest : v 204 = (p : ℤ) :=
    (preserved _ (by rw [mem_writes, mem_scratch]; omega)).trans input.dest
  obtain ⟨u, finish, header, final, halt⟩ := finish_result dstLow dstHi dest stopped full
  have finSub : ({209,p} : Finset ℕ) ⊆ E := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes, mem_scratch]
    omega
  have path : Trace w E (encoder reply) m u (cost reply xs) :=
    (setup.mono (scratch_subset ..)).seq ((marked.mono markSub).seq
      ((loop.mono loopSub).seq (finish.mono finSub)))
  exact ⟨u, path, ⟨dstLow, header, final.tagged, final.cursor, path.frame⟩, halt⟩

theorem Layout.fits (layout : Layout w reply a p xs.length k) (h : Widths xs k) :
    p+1+(message reply xs).length ≤ w.hi := by
  have := layout.dstHi
  have := h.fits reply
  omega

theorem Layout.disjoint (layout : Layout w reply a p xs.length k) (h : Widths xs k) :
    Disjoint (rg a xs.length) (rg p (1+(message reply xs).length)) :=
  layout.separate.mono_right (rg_mono (h.fits reply))

theorem Widths.mono (h : Widths xs k) {l : ℕ} (le : k ≤ l) : Widths xs l :=
  fun z hz => (h z hz).trans le

/-- Static allocation and a data width bound suffice for the exact path. -/
theorem encoder_trace (layout : Layout w reply a p xs.length k)
    (input : Input m a p xs) (wide : Widths xs k) (width : k ≤ w.width) :
    ∃ u, Trace w (writes p (1+(message reply xs).length)) (encoder reply) m u (cost reply xs) ∧
      Complete m a p xs.length (message reply xs) u :=
  encoder_trace_exact layout.srcLow layout.dstLow layout.srcHi (layout.fits wide)
    (layout.disjoint wide) input (fun z hz => data_word ((wide z hz).trans width))

/-- No source pointer or field count is read in the failure case. -/
theorem failure_trace (lo : 257 < p) (hi : p+2 ≤ w.hi) (dest : m 204 = (p : ℤ)) :
    ∃ u, Trace w {201,208,p,p+1} failure m u 5 ∧ Result m p [false] u := by
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wq : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := p+1) (by omega)
  have n201 : 201 ≠ p+1 := by omega
  have n204 : 204 ≠ p+1 := by omega
  have n208 : 208 ≠ p+1 := by omega
  have safe : safeBlock w failureOps m := by
    simp [failureOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, dest, wp, wq, Writer.word_one, n201, n204, n208]
    omega
  have written : writesIn {201,208,p,p+1} failureOps m := by
    simp [failureOps, writesIn, Named.Op.lower, Op.eval, Op.writeAddress,
      Finsupp.update_apply, dest, n204]
  have path := Writer.block_trace failureOps safe written
  have sub : ({201,208,p,p+1} : Finset ℕ) ⊆ writes p 2 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes, mem_scratch]
    omega
  refine ⟨_, path, lo, ?_, Writer.tagged_single ?_, ?_, path.frame.mono sub⟩
  all_goals
    simp [failureOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dest,
      n201, n204, n208, Ne.symm n201, show 201 ≠ p by omega, tag]

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.encoder_trace_exact
#print axioms CVPRelease.OutStream.encoder_trace
#print axioms CVPRelease.OutStream.failure_trace
