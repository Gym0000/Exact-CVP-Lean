import ExactCVP.ReleaseShotStoreStep

/-! # A forward row copy driven by a descending counter -/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SVPBoost (Reply)
open Edge (ExactRun Observed)
open ScoreRAM (Traced)

variable {W : Window} {m y : Memory} {F d dest n l k : ℕ} {r : Reply n}

theorem Reading.keep (h : Reading d r m) (lay : Layout F d dest n)
    (fr : SameOutside (writes dest n) m y) : Reading d r y := by
  have := lay.high
  have := lay.sep
  exact ⟨(fr _ (by rw [mem_writes]; omega)).trans h.bit,
    fun z eq i => (fr _ (by rw [mem_writes]; omega)).trans (h.cells z eq i)⟩

/-- The first n-k outputs are already final. The next source address
is tracked conditionally, so arbitrary partially parsed words are harmless. -/
structure Filling (d dest : ℕ) (r : Reply n) (k : ℕ) (m : Memory) : Prop where
  input : Reading d r m
  one : m 20 = 1
  count : m 21 = (k : ℤ)
  dst : m 126 = ((dest+(n-k) : ℕ) : ℤ)
  src : Source d (n-k) r m
  written : ∀ i : Fin n, i.val < n-k → m (dest+i.val) = r.getD 0 i

theorem loop_sub (dest n : ℕ) : loopWrites dest n ⊆ writes dest n :=
  (Finset.subset_insert ..).trans (Finset.subset_insert ..)

theorem loop_ctrl (dest n : ℕ) : ctl ∈ loopWrites dest n := mem_loop.mpr (.inr (.inr (.inl rfl)))

theorem Filling.control (h : Filling d dest r k m) (lay : Layout F d dest n) :
    Filling d dest r k (m.update ctl 1) := by
  have fr := (SameOutside.refl _ m).update ((loop_sub dest n) (loop_ctrl dest n)) 1
  have eq : ctl = 256 := rfl
  have := lay.high
  refine ⟨h.input.keep lay fr, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [Finsupp.update_apply, eq, h.one]
  · simp [Finsupp.update_apply, eq, h.count]
  · simp [Finsupp.update_apply, eq, h.dst]
  · intro z hz
    simp [Finsupp.update_apply, eq, h.src.ptr z hz]
  · intro hz
    simp [Finsupp.update_apply, eq, h.src.zero hz]
  · intro i hi
    simp [Finsupp.update_apply, eq, show dest+i.val ≠ 256 by omega, h.written i hi]

/-- Initialization reads only the rank, decoded base and positive shot count. -/
theorem init_exact (lay : Layout W.hi d dest n) (h : Entry d dest l r m)
    (wl : addressBits l ≤ (W.env 0).width) :
    ∃ y, Traced W (block initOps) m y 5 (writes dest n) [none,none,none,none,none] ∧
      y 125 = ((l-1 : ℕ) : ℤ) ∧ Filling d dest r n y := by
  have := lay.high
  have := lay.sep
  have := lay.room
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W initOps m := by
    simp [initOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, h.rank, h.src, h.left, wn, wd, wl, w1, w0]
    omega
  have wr : writesIn (writes dest n) initOps m := by
    simp [initOps, writesIn, lower, writeAddress, mem_writes]
  have path := ExactRun.ofBlock initOps safe wr
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [initOps, lower]) rfl⟩, ?_,
    h.toReading.keep lay path.frame, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [initOps, evalBlock, lower, eval, Finsupp.update_apply, h.left, Nat.cast_sub h.pos]
  · simp [initOps, evalBlock, lower, eval, Finsupp.update_apply]
  · simp [initOps, evalBlock, lower, eval, Finsupp.update_apply, h.rank]
  · simp [initOps, evalBlock, lower, eval, Finsupp.update_apply, h.ptr]
  · intro z hz
    simp [initOps, evalBlock, lower, eval, Finsupp.update_apply, h.src]
  · intro hz
    simp [initOps, evalBlock, lower, eval, Finsupp.update_apply]
  · intro i hi
    omega

theorem body_exact (lay : Layout W.hi d dest n) (k : Fin n) (h : Filling d dest r (k.val+1) m)
    (wide : Fits (W.env 0).width r) :
    ∃ y, Traced W body m y 6 (loopWrites dest n) (cellLog d dest r k.rev) ∧
      Filling d dest r k.val y := by
  have idx : k.rev.val = n-(k.val+1) := by simp [Fin.rev]
  have next : k.rev.val+1 = n-k.val := by omega
  have lo := lay.high
  have sep := lay.sep
  have endp := lay.room
  have src := h.src
  have dst := h.dst
  rw [← idx] at src dst
  obtain ⟨a, read, val, after⟩ := guard_exact lay k.rev h.input h.one src wide
  have one := (read.frame 20 (by decide)).trans h.one
  have count := (read.frame 21 (by decide)).trans h.count
  have ptr := (read.frame 126 (by decide)).trans dst
  obtain ⟨y, put, word, endPtr, left⟩ :=
    put_exact (by omega) (by omega) (by omega) one count ptr val (wide k.rev)
  have incl : readWrites ⊆ cellWrites (dest+k.rev.val) :=
    (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
  have sub : putWrites (dest+k.rev.val) ⊆ cellWrites (dest+k.rev.val) := by
    intro a ha
    simp only [putWrites, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_cell]
    omega
  have tr := (read.enlarge incl).seq (put.enlarge sub)
  have full := tr.enlarge (cell_sub dest k.rev)
  refine ⟨y, full, h.input.keep lay (full.frame.mono (loop_sub dest n)),
    (full.frame 20 (by rw [mem_loop]; omega)).trans h.one, left, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← next, ← Nat.add_assoc]
    exact endPtr
  · intro z hz
    rw [← next]
    exact (put.frame _ (by simp [putWrites]; omega)).trans (after.ptr z hz)
  · intro hz
    exact (put.frame _ (by simp [putWrites]; omega)).trans (after.zero hz)
  · intro i hi
    by_cases eq : i = k.rev
    · subst i
      exact word
    have ne : i.val ≠ k.rev.val := mt Fin.ext eq
    exact (tr.frame _ (by rw [mem_cell]; omega)).trans (h.written i (by omega))

/-- One structured witness carries the exact tick count, all prefix
writes, the complete indirect-access log, and the stored vector. -/
theorem exact_run (lay : Layout W.hi d dest n) (h : Entry d dest l r m)
    (wl : addressBits l ≤ (W.env 0).width) (wide : Fits (W.env 0).width r) :
    ∃ y, Traced W text m y (ticks n) (writes dest n) (accessLog d dest r) ∧
      Stored d dest l r y := by
  obtain ⟨a, init, left, inv⟩ := init_exact lay h wl
  have bound : n ≤ W.hi := (Nat.le_add_left ..).trans lay.room
  obtain ⟨y, loop, done, _⟩ := Traced.countdown (reg := ⟨21, by decide⟩) (b := body)
    (I := Filling d dest r) (f := fun k : Fin n => cellLog d dest r k.rev) (k := 6)
    lay.control (loop_ctrl dest n) bound (fun _ => rfl) (fun _ _ h => h.count)
    (fun _ _ h => h.control lay) (fun k _ h => body_exact lay k h wide) inv
  have high := lay.high
  exact ⟨y, init.seq (loop.enlarge (loop_sub dest n)), done.input,
    fun i => done.written i i.isLt, (loop.frame _ (by rw [mem_loop]; omega)).trans left, done.dst⟩

theorem contract (lay : Layout W.hi d dest n) (h : Entry d dest l r m)
    (wl : addressBits l ≤ (W.env 0).width) (wide : Fits (W.env 0).width r) :
    Runs W text m (ticks n) (writes dest n) (fun y =>
      Stored d dest l r y ∧ WordsAt y dest (List.ofFn (r.getD 0)) ∧ SameOutside (writes dest n) m y) ∧
    PrefixIn text m (ticks n) (writes dest n) ∧ Observed text m (accessLog d dest r) := by
  obtain ⟨_, tr, result⟩ := exact_run lay h wl wide
  exact ⟨tr.runs ⟨result, Edge.rowAt_iff_words.mp result.row, tr.frame⟩, tr.writes, tr.accesses⟩

end CVPRelease.ShotStore
