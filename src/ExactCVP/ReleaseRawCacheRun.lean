import ExactCVP.ReleaseRawCacheAdapters

/-! # Frame and exact execution of the complete cache update -/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (bits Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column basis)
open Edge (ExactRun)

variable {x u f m n w j : ℕ} {D : ℤ} {s r t v : Memory} {X : Data m n} {y : Column m}

/-- The middle image uses two adjacent arrays and leaves the flag header alone. -/
theorem mem_full :
    j ∈ CacheRAM.fullWrites f (base f m n) m n ↔
      (20 ≤ j ∧ j < 28) ∨ (30 ≤ j ∧ j ≤ 40) ∨ (210 ≤ j ∧ j ≤ 216) ∨
      j = 220 ∨ (224 ≤ j ∧ j ≤ 228) ∨ j = 256 ∨ (f ≤ j ∧ j < dest f m n) := by
  simp only [CacheRAM.fullWrites, CacheRAM.prepareWrites, CacheRAM.savedRegs,
    GramRAM.fullWrites, GramRAM.stageWrites, CacheRAM.restoredRegs, CacheRAM.writes,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    GramRAM.mem_stageLocal, CacheRAM.mem_bank, dest, base]
  omega

/-- All possible writes, including the control word and the three changed header cells. -/
theorem mem_writes :
    j ∈ writes f m n ↔
      (20 ≤ j ∧ j < 28) ∨ (30 ≤ j ∧ j ≤ 40) ∨ (210 ≤ j ∧ j ≤ 216) ∨
      j = 220 ∨ (224 ≤ j ∧ j ≤ 228) ∨ (230 ≤ j ∧ j ≤ 232) ∨
      (244 ≤ j ∧ j ≤ 246) ∨ j = 256 ∨ (f ≤ j ∧ j < dest f m n) := by
  simp only [writes, setupWrites, finishWrites, Finset.mem_union, Finset.mem_insert,
    mem_rg, mem_full]
  omega

/-- These facts hold throughout the run, even in the middle of a Gram update. -/
structure Preserved (f m n : ℕ) (s v : Memory) : Prop where
  header : ∀ j, 240 ≤ j → j ≤ 255 → j ≠ 244 → j ≠ 245 → j ≠ 246 → v j = s j
  high : ∀ j, 257 ≤ j → j < f → v j = s j
  tail : ∀ j, dest f m n ≤ j → v j = s j
  clean : Guest.Clean (dest f m n) v

theorem preserve (hf : 258 ≤ f) (clean : Guest.Clean f s)
    (fr : SameOutside (writes f m n) s v) : Preserved f m n s v := by
  have le : f ≤ dest f m n := (Nat.le_add_right f ((n+1)*m)).trans (Nat.le_add_right ..)
  have tail (i : ℕ) (hi : dest f m n ≤ i) : v i = s i :=
    fr _ (by rw [mem_writes]; omega)
  exact ⟨fun _ _ _ _ _ _ => fr _ (by rw [mem_writes]; omega),
    fun _ _ _ => fr _ (by rw [mem_writes]; omega), tail,
    fun i hi => (tail i hi).trans (clean _ (le.trans hi))⟩

/-- Both physical tables, the updated flag header, the next arguments and the cache
are simultaneous facts about the return memory. -/
structure Output (x u f : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (w : ℕ)
    (s v : Memory) : Prop extends Copied x u f v, Next n (base f m n) v, Preserved f m n s v where
  source : GramRAM.Packed v x X y
  gram : GramRAM.Packed v f (GramCore.run X y n).cols (GramCore.run X y n).target
  materialized : CacheRAM.Materialized (base f m n) (GramRebase.cache D X y) v
  fits : Edge.RegionFits v (base f m n) (CacheRAM.cells n) (GramActual.field m n w)
  scale : v 38 = (GramCore.run X y n).denom
  gramDen : v 214 = (GramCore.run X y n).denom

theorem finish_keep (fr : SameOutside finishWrites t v) (i : ℕ) (hi : 233 ≤ i) :
    v i = t i :=
  fr _ (by rw [finishWrites, Finset.mem_insert, mem_rg]; omega)

theorem copied_keep (hf : 258 ≤ f) (h : Copied x u f r)
    (fr : SameOutside (CacheRAM.fullWrites f (base f m n) m n) r t)
    (last : SameOutside finishWrites t v) : Copied x u f v := by
  have keep (i : ℕ) (lo : 244 ≤ i) (hi : i ≤ 246) : v i = r i :=
    (finish_keep last _ (by omega)).trans (fr _ (by rw [mem_full]; omega))
  exact ⟨(keep _ le_rfl (by decide)).trans h.cols,
    (keep _ (by decide) (by decide)).trans h.change, (keep _ (by decide) le_rfl).trans h.free⟩

theorem materialized_keep {a : ℕ} {C : LevelReuse.Cache n}
    (ha : 233 ≤ a) (h : CacheRAM.Materialized a C t)
    (fr : SameOutside finishWrites t v) : CacheRAM.Materialized a C v := by
  have ht : 233 ≤ CacheRAM.targets a n := ha.trans (Nat.le_add_right ..)
  have hd : 233 ≤ CacheRAM.diagonals a n := ht.trans (Nat.le_add_right ..)
  have hp : 233 ≤ CacheRAM.predecessors a n := hd.trans (Nat.le_add_right ..)
  have he : 233 ≤ CacheRAM.denominator a n := hp.trans (Nat.le_add_right ..)
  exact ⟨fun i j => (finish_keep fr _ (by omega)).trans (h.entries i j),
    fun i => (finish_keep fr _ (ht.trans (Nat.le_add_right ..))).trans (h.target i),
    fun i => (finish_keep fr _ (hd.trans (Nat.le_add_right ..))).trans (h.diag i),
    fun i => (finish_keep fr _ (hp.trans (Nat.le_add_right ..))).trans (h.prev i),
    (finish_keep fr _ he).trans h.den, h.positive⟩

/-- Sequence exact executions while retaining the tight union of the three write sets. -/
theorem compose (start : ExactRun (window f m n w) (block setupOps) s r 12 setupWrites)
    (middle : ExactRun (window f m n w) CacheRAM.fullText r t (CacheRAM.fullTicks m n)
      (CacheRAM.fullWrites f (base f m n) m n))
    (last : ExactRun (window f m n w) (block finishOps) t v 8 finishWrites) :
    ExactRun (window f m n w) text s v (ticks m n) (writes f m n) :=
  (start.enlarge Finset.subset_union_left).seq
    ((middle.enlarge (Finset.subset_union_left.trans Finset.subset_union_right)).seq
      (last.enlarge (Finset.subset_union_right.trans Finset.subset_union_right)))

theorem output_of_frames (h : Input x u f D X y s)
    (ind : LinearIndependent ℚ (basis X).col) (small : GramRAM.Small w X y)
    (den : bits D ≤ w) (saved : Copied x u f r)
    (full : CacheRAM.Complete f x (base f m n) D X y t) (next : Next n (base f m n) v)
    (middle : SameOutside (CacheRAM.fullWrites f (base f m n) m n) r t)
    (last : SameOutside finishWrites t v) (whole : SameOutside (writes f m n) s v) :
    Output x u f D X y w s v := by
  have hx := h.layout.high
  have hf := h.layout.highFree
  have ha : 233 ≤ base f m n := by unfold base; omega
  refine ⟨copied_keep hf saved middle last, next, preserve hf h.clean whole,
    fun j hj i => (finish_keep last _ (by omega)).trans (full.xs j hj i),
    fun j hj i => (finish_keep last _ (by omega)).trans (full.ys j hj i),
    materialized_keep ha full.cache last, ?_,
    (last 38 (by decide)).trans (full.agree.trans full.gramDen),
    (last 214 (by decide)).trans full.gramDen⟩
  intro i hi
  rw [finish_keep last _ (by omega)]
  exact full.toBuilt.region ind small den i hi

theorem execute (h : Input x u f D X y s)
    (ind : LinearIndependent ℚ (basis X).col) (small : GramRAM.Small w X y)
    (pos : 0 < D) (den : bits D ≤ w) :
    ∃ v, ExactRun (window f m n w) text s v (ticks m n) (writes f m n) ∧
      Output x u f D X y w s v := by
  have lay := h.layout.cache w
  obtain ⟨r, start, ready⟩ := setup_exact h den
  obtain ⟨t, middle, full⟩ := CacheRAM.full_exact lay h.layout.sep ready.initial ind small pos
    (den_fits f m n den) le_rfl
  obtain ⟨v, last, next⟩ := finish_exact lay full.count full.base
  have whole := compose start middle last
  exact ⟨v, whole, output_of_frames h ind small den ready.pointers full next middle.frame
    last.frame whole.frame⟩

theorem runs (h : Input x u f D X y s)
    (ind : LinearIndependent ℚ (basis X).col) (small : GramRAM.Small w X y)
    (pos : 0 < D) (den : bits D ≤ w) :
    Runs (window f m n w) text s (ticks m n) (writes f m n) (Output x u f D X y w s) := by
  obtain ⟨_, path, post⟩ := execute h ind small pos den
  exact path.runs post

#print axioms mem_full
#print axioms mem_writes
#print axioms preserve
#print axioms finish_keep
#print axioms copied_keep
#print axioms materialized_keep
#print axioms compose
#print axioms output_of_frames
#print axioms execute
#print axioms runs

end CVPRelease.RawCache
