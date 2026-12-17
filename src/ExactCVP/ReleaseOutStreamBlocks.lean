import ExactCVP.ReleaseOutStreamCode

/-! # Physical setup, marker store, indirect read and final header store -/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {m : Memory} {a p q n : ℕ} {z : ℤ} {reply : Bool}

theorem setup_trace (room : 257 < p) (ha : a ≤ w.hi) (hn : n ≤ w.hi) (hp : p < w.hi)
    (src : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (dest : m 204 = (p : ℤ)) :
    ∃ u, Trace w scratch (block setupOps) m u 5 ∧
      u 205 = (a : ℤ) ∧ u 206 = (n : ℤ) ∧ u 208 = 1 ∧ u 201 = ((p+1 : ℕ) : ℤ) := by
  have wa : addressBits a ≤ (w.env 0).width := address_word ha
  have wn : addressBits n ≤ (w.env 0).width := address_word hn
  have wp : addressBits p ≤ (w.env 0).width := address_word hp.le
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨_, Writer.block_trace setupOps ?_ ?_, ?_⟩
  · simp [setupOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, src, count, dest, wa, wn, wp, zero, Writer.word_one]
    omega
  · simp [setupOps, writesIn, Named.Op.lower, Op.writeAddress, mem_scratch]
  · simp [setupOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, src, count, dest]

/-- The marker is written before any coefficient, even with a zero counter. -/
theorem mark_trace (lo : 257 < q) (hi : q + (lead reply).length ≤ w.hi)
    (one : m 208 = 1) (cur : m 201 = (q : ℤ)) :
    ∃ u, Trace w ({209, 201} ∪ rg q (lead reply).length) (mark reply) m u (3 * (lead reply).length) ∧
      Writer.Emitted q (lead reply) u := by
  cases reply with
  | false => exact ⟨m, Build.Trace.skip .., Writer.emitted_nil cur⟩
  | true =>
    change q + 1 ≤ w.hi at hi
    have wq : addressBits q ≤ (w.env 0).width := address_word (by omega)
    have ne201 : 201 ≠ q := by omega
    have ne208 : 208 ≠ q := by omega
    refine ⟨_, Writer.block_trace successOps ?_ ?_, Writer.tagged_single ?_, ?_⟩
    · simp [successOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
        operands, Op.eval, Finsupp.update_apply, cur, one, wq, Writer.word_one, Writer.word_two,
        ne201, ne208]
      omega
    · simp [successOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
        Finsupp.update_apply, cur, lead]
    · simp [successOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur,
        Ne.symm ne201, tag]
    · simp [successOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, cur, one,
        ne201, ne208, lead]

/-- The load is priced at the actual signed word in memory. -/
theorem fetch_trace (lo : 257 < a) (hi : a + (n+1) ≤ w.hi)
    (ptr : m 205 = (a : ℤ)) (count : m 206 = ((n+1 : ℕ) : ℤ)) (one : m 208 = 1)
    (head : m a = z) (word : bits z ≤ (w.env 0).width) :
    ∃ u, Trace w {200,205,206} (block fetchOps) m u 3 ∧
      u 200 = z ∧ u 205 = ((a+1 : ℕ) : ℤ) ∧ u 206 = (n : ℤ) := by
  have wa : addressBits a ≤ (w.env 0).width := address_word (by omega)
  have wn : bits (m 206) ≤ (w.env 0).width := by rw [count]; exact address_word (by omega)
  refine ⟨_, Writer.block_trace fetchOps ?_ ?_, ?_⟩
  · simp [fetchOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, ptr, head, word, wa, wn, one, Writer.word_one]
    omega
  · simp [fetchOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [fetchOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, count,
      head, one]

/-- Compute the bit count from two addresses, then backfill the header.
No payload word is touched here. -/
theorem finish_trace (lo : 257 < p) (hi : p+1+n ≤ w.hi)
    (dest : m 204 = (p : ℤ)) (one : m 208 = 1) (cur : m 201 = ((p+1+n : ℕ) : ℤ)) :
    ∃ u, Trace w {209,p} (block finishOps) m u 3 ∧ u p = (n : ℤ) := by
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wc : bits (m 201) ≤ (w.env 0).width := by rw [cur]; exact address_word hi
  have ws : bits (m 201 - m 208) ≤ (w.env 0).width := by
    rw [show m 201 - m 208 = ((p+n : ℕ) : ℤ) by omega]
    exact address_word (by omega)
  have wl : bits (m 201 - m 208 - (p : ℤ)) ≤ (w.env 0).width := by
    rw [show m 201 - m 208 - (p : ℤ) = (n : ℤ) by omega]
    exact address_word (by omega)
  rw [one] at ws wl
  refine ⟨_, Writer.block_trace finishOps ?_ ?_, ?_⟩
  · simp [finishOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, Op.eval, Finsupp.update_apply, one, dest, wp, wc, ws, wl, Writer.word_one]
    omega
  · simp [finishOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, dest]
  · simp [finishOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dest, one]
    omega

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.setup_trace
#print axioms CVPRelease.OutStream.mark_trace
#print axioms CVPRelease.OutStream.fetch_trace
#print axioms CVPRelease.OutStream.finish_trace
