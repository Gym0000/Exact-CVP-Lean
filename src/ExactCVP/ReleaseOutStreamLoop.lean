import ExactCVP.ReleaseOutStreamBlocks

/-!
# A single placed loop for the whole array

The induction works on the unread suffix. Each recursive trace permits
writes only from its own cursor onwards, so even the intermediate writes
of every later field leave the earlier tags intact.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

/-- Register state at a guard, after any backward control transfer. -/
structure Active (a q n : ℕ) (m : Memory) : Prop where
  ptr : m 205 = (a : ℤ)
  cur : m 201 = (q : ℤ)
  count : m 206 = (n : ℤ)
  one : m 208 = 1

/-- The failed guard performs the final forward transfer through cell 256. -/
structure Stopped (last : ℕ) (u : Memory) : Prop where
  ptr : u 205 = (last : ℤ)
  count : u 206 = 0
  one : u 208 = 1
  control : u ctl = 1

variable {w : Window} {m u : Memory} {a q n d : ℕ} {z : ℤ} {xs : List ℤ}

theorem protect_source (lo : 257 < a) (sep : Disjoint (rg a n) (rg q d)) :
    Disjoint (writes q d) (rg a n) := by
  apply Finset.disjoint_left.mpr
  intro i hi src
  rcases mem_writes.mp hi with hi | hi
  · rw [mem_scratch] at hi
    rw [mem_rg] at src
    omega
  · exact Finset.disjoint_left.mp sep src (mem_rg.mpr hi)

theorem transfer_keep (m : Memory) {i : ℕ} (ne : i ≠ 256) :
    (m.update ctl 1) i = m i := by
  change (m.update 256 1) i = _
  simp [Finsupp.update_apply, ne]

/-- One load and one call. The body returns the tag slice and the register
state *after* the back edge, which can be passed directly to the next guard. -/
theorem body_trace (srcLow : 257 < a) (dstLow : 257 < q)
    (srcHi : a+(n+1) ≤ w.hi) (dstHi : q+(Signed.ofInt z).wire.length ≤ w.hi)
    (head : m a = z) (word : bits z ≤ (w.env 0).width) (reg : Active a q (n+1) m) :
    ∃ u, Trace w (writes q (Signed.ofInt z).wire.length) body m u
        (3 + Writer.ticks (bits z)) ∧
      Tagged (u.update ctl 1) q (Signed.ofInt z).wire ∧
      Active (a+1) (q+(Signed.ofInt z).wire.length) n (u.update ctl 1) := by
  obtain ⟨v, load, input, next, dec⟩ :=
    fetch_trace srcLow srcHi reg.ptr reg.count reg.one head word
  have cur : v 201 = (q : ℤ) := (load.frame _ (by simp)).trans reg.cur
  have one : v 208 = 1 := (load.frame _ (by simp)).trans reg.one
  obtain ⟨u, emit, out⟩ := Writer.writer_trace input cur dstLow dstHi word
  have sub : ({200,205,206} : Finset ℕ) ⊆ writes q (Signed.ofInt z).wire.length := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes, mem_scratch]
    omega
  refine ⟨u, (load.mono sub).seq (emit.mono (writer_subset ..)), ?_, ?_⟩
  · apply Writer.tagged_congr out.tagged
    intro i h _
    exact transfer_keep _ (by omega)
  · refine ⟨?_, (transfer_keep _ (by decide)).trans out.cursor, ?_, ?_⟩
    · exact (transfer_keep _ (by decide)).trans ((out.kept _ (by decide) (by decide)).trans next)
    · exact (transfer_keep _ (by decide)).trans ((out.kept _ (by decide) (by decide)).trans dec)
    · exact (transfer_keep _ (by decide)).trans ((out.kept _ (by decide) (by decide)).trans one)

/-- The exact length is only a bound in this theorem. Neither it nor a
width table is carried in memory. -/
theorem fields_trace (srcLow : 257 < a) (dstLow : 257 < q)
    (srcHi : a+xs.length ≤ w.hi) (dstHi : q+(encode xs).length ≤ w.hi)
    (sep : Disjoint (rg a xs.length) (rg q (encode xs).length))
    (src : WordsAt m a xs) (wide : Widths xs (w.env 0).width)
    (reg : Active a q xs.length m) :
    ∃ u, Trace w (writes q (encode xs).length) fields m u (loopCost xs) ∧
      Writer.Emitted q (encode xs) u ∧ Stopped (a+xs.length) u := by
  induction xs generalizing m a q with
  | nil =>
    have off : m 206 = 0 := reg.count
    have word : bits (m 206) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    have room : ctl < w.hi := by change 256 < w.hi; omega
    refine ⟨_, Writer.loop_done (r := r[206]) (body := body) room (ctl_mem ..)
      (show ¬0 < m 206 by omega) word, Writer.emitted_nil ?_, ?_⟩
    · exact (transfer_keep _ (by decide)).trans reg.cur
    · exact ⟨(transfer_keep _ (by decide)).trans reg.ptr,
        (transfer_keep _ (by decide)).trans off, (transfer_keep _ (by decide)).trans reg.one,
        by simp [Finsupp.update_apply]⟩
  | cons z zs ih =>
    let d := (Signed.ofInt z).wire.length
    let l := (encode zs).length
    have len : (encode (z :: zs)).length = d + l := length_cons z zs
    rw [len] at dstHi sep
    rw [List.length_cons] at srcHi sep reg
    obtain ⟨head, rest⟩ := wordsAt_cons.mp src
    obtain ⟨word, widths⟩ := widths_cons.mp wide
    have on : 0 < m 206 := by have := reg.count; omega
    have test : bits (m 206) ≤ (w.env 0).width := by rw [reg.count]; exact address_word (by omega)
    obtain ⟨u, runOne, tags, next⟩ := body_trace srcLow dstLow srcHi
      (show q+d ≤ w.hi by omega) head word reg
    have srcSub : rg (a+1) zs.length ⊆ rg a (zs.length+1) := rg_subset (by omega) (by omega)
    have first : rg q d ⊆ rg q (d+l) := rg_mono (by omega)
    have last : rg (q+d) l ⊆ rg q (d+l) := rg_subset (by omega) (by omega)
    have tall : 257 < a+1 := by omega
    have data := wordsAt_frame rest (runOne.frame.update (ctl_mem ..) 1)
      (protect_source tall (sep.mono srcSub first))
    obtain ⟨v, tail, out, done⟩ := ih tall (show 257 < q+d by omega) (by omega)
      (show q+d+l ≤ w.hi by omega) (sep.mono srcSub last) data widths next
    have room : ctl < w.hi := by change 256 < w.hi; omega
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [len, loopCost]
      exact Writer.loop_more (r := r[206]) room (ctl_mem ..) on test
        (runOne.mono (writes_subset le_rfl (by change q+d ≤ _; omega)))
        (tail.mono (writes_subset (by omega) (by change q+d+l ≤ _; omega)))
    · change Writer.Emitted q ((Signed.ofInt z).wire ++ encode zs) v
      apply Writer.emitted_append _ out
      apply Writer.tagged_congr tags
      intro i lo hi
      apply tail.frame
      rw [mem_writes, mem_scratch]
      change i < q+d at hi
      omega
    · rw [List.length_cons, show a+(zs.length+1) = a+1+zs.length by omega]
      exact done

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.body_trace
#print axioms CVPRelease.OutStream.fields_trace
