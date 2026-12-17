import ExactCVP.ReleaseGramRAMLayout

/-! # Second pass with a resident multiplier -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

structure BlendInv (p q r : ℕ) (d e l : ℤ) (v x y : Column m) (k : ℕ) (s : Mem) : Prop where
  input : Input p q r d e v x (mixed d e l v y k) s
  counter : Counter s k
  value : s 220 = l

theorem BlendInv.control (h : BlendInv p q r d e l v x y k s) (lay : Layout W p q r m) :
    BlendInv p q r d e l v x y k (s.update ctl 1) := by
  have ctrl : ctl ∈ dotWrites := mem_dotWrites.mpr (.inr (.inr rfl))
  exact ⟨h.input.keep lay ((SameOutside.refl _ s).update ctrl 1), h.counter.control,
    by simp [show ctl = 256 from rfl, Finsupp.update_apply, h.value]⟩

theorem BlendInv.old (i : Fin m) (h : BlendInv p q r d e l v x y (i.val+1) s) :
    s (r+i.val) = y i := by
  simpa [mixed] using h.input.ys i

/-- At the next index both source words still fit w, irrespective of how
wide the earlier results were. The frame before enlargement has a single
possible high write. -/
theorem BlendInv.round (h : BlendInv p q r d e l v x y (k+1) s) (lay : Layout W p q r m)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m) (hl : ramBits l ≤ dotWidth w m)
    (hv : Fits w v) (hy : Fits w y) (width : projectWidth w m ≤ (W.env 0).width)
    (hk : k < m) :
    ∃ u, ExactRun W blendBody s u 10 (blendWrites r m) ∧ BlendInv p q r d e l v x y k u := by
  let i : Fin m := ⟨k, hk⟩
  have ww := (word_le_dot w m).trans ((dot_le_project w m).trans width)
  obtain ⟨a, read, regs⟩ := fetch_exact ⟨213, by decide⟩ (by decide) i lay.rows
    h.input.pivot h.input.residual h.counter (h.input.vs i) (h.old i)
    ((hv i).trans ww) ((hy i).trans ww)
  have input := h.input.keep lay (read.frame.mono scratch_sub)
  have value := (read.frame 220 (by rw [mem_scratch]; omega)).trans h.value
  obtain ⟨lo, hi⟩ := (lay.rows.addresses i).2
  obtain ⟨u, write, count, put⟩ := store_exact lo hi regs input.denom input.scale value
    hd he hl (hv i) (hy i) width
  have path := (read.enlarge (Finset.subset_insert (r+i.val) _)).seq write
  have next := one_cell lay.rLow i h.input.ys path.frame put
  have full := path.enlarge (slot_sub r i)
  exact ⟨u, full, h.input.replace lay (full.frame.mono (blend_sub r m)) next, count,
    (keep_lambda lay.rLow full.frame).trans h.value⟩

theorem blend_start (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (value : s 220 = l) :
    ∃ a, ExactRun W (block startOps) s a 2 (blendWrites r m) ∧
      BlendInv p q r d e l v x y m a := by
  obtain ⟨a, init, counter⟩ := start_exact lay.rows.room lay.toDotLayout.dim input.dim
  refine ⟨a, init.enlarge Finset.subset_union_left, ?_, counter,
    (init.frame 220 (by rw [mem_scratch]; omega)).trans value⟩
  rw [mixed_start]
  exact input.keep lay (init.frame.mono scratch_sub)

/-- Pass two does not read the original column. The old residual is consumed
once, and the multiplier in 220 is preserved at every prefix. -/
theorem blend_exact (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (value : s 220 = l) (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hl : ramBits l ≤ dotWidth w m) (hv : Fits w v) (hy : Fits w y)
    (width : projectWidth w m ≤ (W.env 0).width) :
    ∃ u, ExactRun W blendText s u (blendTicks m) (blendWrites r m) ∧
      BlendInv p q r d e l v x y 0 u ∧ u ctl = 1 := by
  obtain ⟨a, init, start⟩ := blend_start lay input value
  have ctrl : ctl ∈ blendWrites r m :=
    Finset.mem_union_left _ (mem_scratch.mpr (.inr rfl))
  obtain ⟨u, path, done, control⟩ := ExactRun.countdown (r := 21) (b := blendBody)
    (I := BlendInv p q r d e l v x y) (ticks := 10) lay.rows.room ctrl lay.toDotLayout.dim
    (fun _ _ h => h.counter.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hd he hl hv hy width hk) start
  exact ⟨u, init.seq path, done, control⟩

#print axioms blend_exact

end CVPRelease.GramRAM
