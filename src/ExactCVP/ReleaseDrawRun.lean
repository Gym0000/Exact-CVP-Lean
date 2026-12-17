import ExactCVP.ReleaseDrawStep

/-!
Exact execution of the reader. The number of steps is fixed before the data,
the program location, and the surrounding program are chosen.
-/

namespace CVPRelease.Draw
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {src : ℕ} {xs : List Bool} {m : Memory} {i j : ℕ}

theorem Ready.finish (b : Bounds w src xs.length) (h : Ready m src xs i 0) :
    OutputAt (m.update ctl 1) src xs := by
  have r := h.transfer b
  have hi : i = xs.length := by simpa using h.split
  exact ⟨r.input, by simpa only [hi, List.take_length] using r.acc,
    by simpa only [hi] using r.ptr, by simpa using r.rem, r.one, by simp⟩

/-- Exact loop clock. Each positive test costs one step, the body six, and
the back edge two. The last test and its exit transfer cost three. -/
theorem scan_exact (b : Bounds w src xs.length) (h : Ready m src xs i j) :
    ∃ u, Steps w scan m u (9 * j + 3) ∧ OutputAt u src xs ∧
      SameOutside writes m u ∧ PrefixIn scan m (9 * j + 3) writes := by
  induction j generalizing i m with
  | zero =>
    have off : ¬ 0 < m 22 := by rw [h.rem]; simp
    have wide : bits (m 22) ≤ (w.env 0).width := by rw [h.rem]; exact Nat.zero_le _
    exact ⟨_, Steps.whileDone off b.room wide, Ready.finish b h,
      (SameOutside.refl writes m).update ctrl_mem 1, prefixIn_whileDone off ctrl_mem⟩
  | succ j ih =>
    have on : 0 < m 22 := by rw [h.rem]; omega
    have wide : bits (m 22) ≤ (w.env 0).width := by
      rw [h.rem]
      have := h.split
      have := b.end_le
      exact address_word (by omega)
    have safe := readBit_safe b h
    have body : Steps w (block readBit) m (evalBlock readBit m) 6 := Steps.block _ safe
    have pre : PrefixIn (block readBit) m 6 writes :=
      prefixIn_block readBit safe (readBit_writes m)
    have fr := (evalBlock_frame (readBit_writes m)).update ctrl_mem 1
    obtain ⟨u, tail, out, frame, rest⟩ := ih ((readBit_ready b h).transfer b)
    rw [show 9 * (j + 1) + 3 = 1 + 6 + 2 + (9 * j + 3) by omega]
    exact ⟨u, Steps.whileMore on b.room wide body tail, out, fr.trans frame,
      prefixIn_whileMore on ctrl_mem body pre rest⟩

/-- The initialization and scan return after exactly the stated number of
instructions. Every write in every support prefix is confined to six cells. -/
theorem pack_exact (b : Bounds w src xs.length) (h : InputAt m src xs) :
    ∃ u, Steps w packText m u (ticks xs.length) ∧ OutputAt u src xs ∧
      SameOutside writes m u ∧ PrefixIn packText m (ticks xs.length) writes := by
  obtain ⟨u, tail, out, fr, pre⟩ := scan_exact b (setup_ready b h)
  have safe := setup_safe b h
  have first := Steps.block setup safe
  have wr := setup_writes m
  rw [show ticks xs.length = setup.length + (9 * xs.length + 3) by
    change 9 * xs.length + 7 = 4 + _
    omega]
  refine ⟨u, first.seq tail, out, (evalBlock_frame wr).trans fr, ?_⟩
  simpa only [Finset.union_self, packText] using prefixIn_seq first (prefixIn_block setup safe wr) pre

/-- Library entry point on arbitrary caller memory. -/
theorem pack_runs (b : Bounds w src xs.length) (h : InputAt m src xs) :
    Runs w packText m (ticks xs.length) writes (fun u => OutputAt u src xs) := by
  obtain ⟨u, path, out, fr, pre⟩ := pack_exact b h
  exact ⟨u, _, path, le_rfl, out, fr, pre⟩

/-- Any following text may consume the value and the preserved caller frame.
Only its own write set and step budget are added to the reader's. -/
theorem pack_then {next : Text} {k : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (b : Bounds w src xs.length) (h : InputAt m src xs)
    (cont : ∀ u, SameOutside writes m u → OutputAt u src xs → Runs w next u k E post) :
    Runs w (.seq packText next) m (ticks xs.length + k) (writes ∪ E) post :=
  (pack_runs b h).seq cont

/-- Concrete placement in an arbitrary program. `Span` includes the real
prefix bounds and charged time. The caller can run any amount of additional
fuel in this same program, including a randomized continuation. -/
theorem pack_placed {P : Program} {s : State} {L : ℕ}
    (b : Bounds w src xs.length) (h : InputAt s.mem src xs)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered packText) s.pc))
    (limit : s.pc + 15 ≤ L) :
    ∃ z : State, z.pc = s.pc + 15 ∧ z.halted = false ∧ OutputAt z.mem src xs ∧
      SameOutside writes s.mem z.mem ∧ WritePrefix P s (ticks xs.length) writes ∧
      Span w L P s z (ticks xs.length) ∧
      ∀ extra, run P (ticks xs.length + extra) s = run P extra z := by
  obtain ⟨u, path, out, fr, pre⟩ := pack_exact b h
  obtain ⟨z, mem, pc, running, runAt⟩ := path s rfl
  have span := runAt P live placed L limit
  refine ⟨z, pc, running live, mem.symm ▸ out, mem.symm ▸ fr, pre P s rfl live placed,
    span, fun extra => ?_⟩
  rw [run_add, span.run, PMF.pure_bind]

end CVPRelease.Draw
