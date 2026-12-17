import ExactCVP.ReleaseDenomRAMBlocks

/-!
# Loop invariants and exact composition

At count k, the first accumulator is the product over [k,l). In the
second loop register 220 is read-only and exactly the suffix [k,l)
of the output has been filled. The code never reads the destination.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {W : Window} {m u : Memory} {s dst l w : ℕ} {q : Fin l → Pair}

variable {k : ℕ}

structure Multiplying (s dst : ℕ) (q : Fin l → Pair) (k : ℕ) (m : Memory) : Prop where
  input : Ready s dst q m
  live : Live m k (suffix q k)

structure Filling (s dst : ℕ) (q : Fin l → Pair) (k : ℕ) (m : Memory) : Prop where
  input : Ready s dst q m
  live : Live m k (product q)
  data : ∀ i : Fin l, k ≤ i.val → m (dst+i.val) = scaled q i

/-- At the boundary the first pass has not written any high memory. -/
structure Multiplied (s dst : ℕ) (q : Fin l → Pair) (m : Memory) : Prop where
  input : Ready s dst q m
  live : Live m 0 (product q)
  control : m ctl = 1

/-- Return convention. All three descriptors and the entire source survive. -/
structure Written (s dst : ℕ) (q : Fin l → Pair) (m : Memory) : Prop where
  input : Ready s dst q m
  live : Live m 0 (product q)
  control : m ctl = 1
  table : ∀ i : Fin l, m (dst+i.val) = scaled q i

theorem Written.result (h : Written s dst q m) : m 220 = (product q : ℤ) := h.live.acc

theorem Written.words (h : Written s dst q m) : WordsAt m dst (List.ofFn (scaled q)) :=
  Edge.rowAt_iff_words.mp h.table

theorem Written.bounds (h : Written s dst q m) (fit : Fits w q) :
    bits (m 220) ≤ workBits l w ∧ ∀ i : Fin l, bits (m (dst+i.val)) ≤ workBits l w := by
  rw [h.result]
  refine ⟨(product_bits q).trans (payload_le fit), fun i => ?_⟩
  rw [h.table i]
  exact (scaled_bits q i).trans (payload_le fit)

theorem ctrl_first : ctl ∈ firstWrites := by decide

theorem ctrl_second : ctl ∈ secondWrites dst l :=
  mem_second.mpr (.inr (.inl rfl))

theorem Multiplying.start (h : Ready s dst q m) (lay : Layout W s dst l) :
    ∃ u, ExactRun W (block initOps) m u 3 firstWrites ∧ Multiplying s dst q l u := by
  obtain ⟨u, path, live⟩ := init_exact lay h.count
  have init := path.enlarge (show ({20,21,220} : Finset ℕ) ⊆ firstWrites by decide)
  exact ⟨u, init, h.keep lay (init.frame.mono Finset.subset_union_left),
    by rw [suffix_start]; exact live⟩

theorem Multiplying.control (h : Multiplying s dst q k m) (lay : Layout W s dst l) :
    Multiplying s dst q k (m.update ctl 1) :=
  ⟨h.input.keep lay (((SameOutside.refl firstWrites m).update ctrl_first 1).mono
    Finset.subset_union_left), h.live.control⟩

theorem Multiplying.round (h : Multiplying s dst q (k+1) m) (lay : Layout W s dst l)
    (wide : payload q ≤ (W.env 0).width) (hk : k < l) :
    ∃ u, ExactRun W factorBody m u 6 firstWrites ∧ Multiplying s dst q k u := by
  let i : Fin l := ⟨k, hk⟩
  obtain ⟨a, path, live, ptr⟩ := addr_exact i lay h.input.src h.live
  have prep := path.enlarge addr_first
  have entry := h.input.keep lay (prep.frame.mono Finset.subset_union_left)
  obtain ⟨u, mul, next⟩ := factor_exact i lay entry live ptr wide
  exact ⟨u, prep.seq mul, entry.keep lay (mul.frame.mono Finset.subset_union_left), next⟩

theorem pass1_exact (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W pass1 m u (firstTicks l) firstWrites ∧ Multiplied s dst q u := by
  obtain ⟨a, init, start⟩ := Multiplying.start input lay
  obtain ⟨u, loop, done, ctrl⟩ := ExactRun.countdown (r := 21) (b := factorBody)
    (I := Multiplying s dst q) (ticks := 6) lay.room ctrl_first lay.count
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hk inv => inv.round lay wide hk) start
  exact ⟨u, init.seq loop, done.input, by rw [← suffix_end]; exact done.live, ctrl⟩

theorem Filling.start (h : Multiplied s dst q m) (lay : Layout W s dst l) :
    ∃ u, ExactRun W (block resetOps) m u 1 (secondWrites dst l) ∧ Filling s dst q l u := by
  obtain ⟨u, path, live⟩ := reset_exact lay h.input.count h.live
  have reset := path.enlarge (show ({21} : Finset ℕ) ⊆ secondWrites dst l by
    simp [mem_second])
  exact ⟨u, reset, h.input.keep lay (reset.frame.mono second_subset), live,
    fun i hi => False.elim (i.isLt.not_ge hi)⟩

theorem Filling.control (h : Filling s dst q k m) (lay : Layout W s dst l) :
    Filling s dst q k (m.update ctl 1) := by
  have fr := (SameOutside.refl (secondWrites dst l) m).update ctrl_second 1
  refine ⟨h.input.keep lay (fr.mono second_subset), h.live.control, ?_⟩
  intro i hi
  have ne : dst+i.val ≠ ctl := by
    have := lay.dstLow
    change dst+i.val ≠ 256
    omega
  simp [Finsupp.update_apply, ne, h.data i hi]

theorem scale_subset : ({22,23} : Finset ℕ) ⊆ secondWrites dst l := by
  exact Finset.Subset.trans (show ({22,23} : Finset ℕ) ⊆ {21,22,23} by decide) addr_second

theorem store_subset (i : Fin l) : ({23,dst+i.val} : Finset ℕ) ⊆ secondWrites dst l := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_second]
  omega

theorem Filling.round (h : Filling s dst q (k+1) m) (lay : Layout W s dst l)
    (wide : payload q ≤ (W.env 0).width) (hk : k < l) :
    ∃ u, ExactRun W scaleBody m u 10 (secondWrites dst l) ∧ Filling s dst q k u := by
  let i : Fin l := ⟨k, hk⟩
  obtain ⟨a, addr, live, ptr⟩ := addr_exact i lay h.input.src h.live
  have entry := h.input.keep lay ((addr.enlarge addr_second).frame.mono second_subset)
  obtain ⟨b, scale, live', value, _⟩ := scale_exact i lay entry live ptr wide
  have dest := (scale.frame 212 (by decide)).trans entry.dest
  obtain ⟨u, store, next, cell⟩ := store_exact i lay dest live' value wide
  have path := (addr.enlarge addr_second).seq
    ((scale.enlarge scale_subset).seq (store.enlarge (store_subset i)))
  refine ⟨u, path, h.input.keep lay (path.frame.mono second_subset), next, ?_⟩
  intro r hr
  by_cases he : r = i
  · subst r
    exact cell
  · have diff : r.val ≠ i.val := fun eq => he (Fin.ext eq)
    have high := lay.dstLow
    rw [store.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      scale.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      addr.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    exact h.data r (by change r.val ≠ k at diff; omega)

theorem pass2_exact (lay : Layout W s dst l) (input : Multiplied s dst q m)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W pass2 m u (secondTicks l) (secondWrites dst l) ∧ Written s dst q u := by
  obtain ⟨a, reset, start⟩ := Filling.start input lay
  obtain ⟨u, loop, done, ctrl⟩ := ExactRun.countdown (r := 21) (b := scaleBody)
    (I := Filling s dst q) (ticks := 10) lay.room ctrl_second lay.count
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hk inv => inv.round lay wide hk) start
  exact ⟨u, reset.seq loop, done.input, done.live, ctrl, fun i => done.data i (Nat.zero_le _)⟩

/-- Exact paths for the two consecutive passes, with different frames. -/
theorem denom_exact (lay : Layout W s dst l) (input : Ready s dst q m)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W denomText m u (ticks l) (writes dst l) ∧ Written s dst q u := by
  obtain ⟨a, first, done⟩ := pass1_exact lay input wide
  obtain ⟨u, second, out⟩ := pass2_exact lay done wide
  exact ⟨u, (first.enlarge Finset.subset_union_left).seq (second.enlarge second_subset), out⟩

theorem fits_env (fit : Fits w q) (width : l*w ≤ W.width) :
    payload q ≤ (W.env 0).width := by
  apply (payload_le fit).trans
  unfold workBits Window.env
  dsimp only
  omega

/-- General composable call from raw numerator and positive denominator pairs.
No condition is placed on the initial contents of 220 or the output. -/
theorem denom_run (lay : Layout W s dst l) (input : Ready s dst q m)
    (fit : Fits w q) (width : l*w ≤ W.width) :
    Runs W denomText m (ticks l) (writes dst l) (Written s dst q) := by
  obtain ⟨_, path, result⟩ := denom_exact lay input (fits_env fit width)
  exact path.runs result

#print axioms pass1_exact
#print axioms pass2_exact
#print axioms denom_exact
#print axioms denom_run

end CVPRelease.DenomRAM
