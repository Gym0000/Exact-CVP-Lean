import ExactCVP.ReleaseHotSetupCode

/-! # Certified warm entry and the actual draw-to-loop handoff -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

variable {p F m n b : ℕ} {s u : Memory} {B : Basis m n} {t : Fin m → ℚ}
  {c : Bool} {x : State} {P : Program} {w : Tape n}

/-- State after the allocator and the library's own two-instruction height save. -/
structure Armed (p F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  ptr : Pointers p F m n s
  regs : WarmTargets.Regs s (bases p F m n) n m
  matrix : WarmTargets.MatrixAt s (p+2) B
  target : WarmTargets.ArrayAt s (p+2+2*(m*n)) t
  height : s 209 = (m : ℤ)
  free : s 213 = (shift F m n : ℤ)

structure Drawn (p F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) (s : Memory) : Prop where
  ptr : Pointers p F m n s
  regs : WarmTargets.Regs s (bases p F m n) n m
  input : WarmTargets.Inputs s (bases p F m n) B t w
  height : s 209 = (m : ℤ)
  free : s 213 = (shift F m n : ℤ)

theorem head_exact (e : Source p F B t s) (b : ℕ) :
    ∃ u, ExactRun (window F m n b) head s u 33 scratch ∧ Armed p F B t u := by
  have h := e.room_in b
  obtain ⟨a, start, ready, rect⟩ := allocate_exact h e.toPorts
  obtain ⟨v, desc, ptr, regs, free⟩ := describe_exact h ready rect
  have pre : ExactRun (window F m n b) prelude s v 31 scratch :=
    (start.enlarge (by intro i hi; rw [mem_scratch]; simp only [allocRegs, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at hi; omega)).seq
      (desc.enlarge (by intro i hi; rw [mem_scratch]; simp only [descRegs, Finset.mem_insert, Finset.mem_singleton] at hi; omega))
  have old : WordsAt v p (CVPRelease.Input.fields B t) := by
    intro i
    have := e.high
    exact (pre.frame _ (by rw [mem_scratch]; omega)).trans (e.wire i)
  obtain ⟨mat, tgt⟩ := split old
  have := h.span
  have := h.low
  obtain ⟨u, save, height⟩ := WarmClear.save_exact (V := window F m n b)
    (by omega) (by omega) regs.count
  obtain ⟨args, src, dst, cursor⟩ := WarmClear.saved_inputs (e.layout b) save.frame regs mat tgt free
  exact ⟨u, pre.seq (save.enlarge (by rw [Finset.singleton_subset_iff, mem_scratch]; decide)), ptr.keep (fun i hi =>
    save.frame i (by rw [Finset.mem_singleton]; omega)), args, src, dst, height, cursor⟩

theorem head_runs (e : Source p F B t s) (b : ℕ) :
    Runs (window F m n b) head s 33 scratch (Armed p F B t) ∧ PrefixIn head s 33 scratch := by
  obtain ⟨_, path, result⟩ := head_exact e b
  exact ⟨path.runs result, path.writes⟩

theorem tape_sub : TapeRAM.tapeWrites F n ⊆ writes c F m n := by
  intro i hi
  simp only [TapeRAM.tapeWrites, TapeRAM.descriptors, TapeRAM.writerRegs, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_rg] at hi
  rw [mem_writes, mem_scratch]
  omega

theorem targets_sub : trim (WarmTargets.writes (F+n) (F+n+2*m) m) ⊆ writes c F m n := by
  intro i hi
  rw [trim, Finset.mem_filter, WarmTargets.mem_writes, WarmTargets.mem_scratch,
    WarmTargets.mem_computing, WarmTargets.mem_folding] at hi
  rw [mem_writes, mem_scratch]
  omega

theorem clear_sub : WarmClear.footprint (shift F m n) m n ⊆ writes c F m n := by
  intro i hi
  have le := (cursor_bounds c F m n).1
  unfold stop at le
  rw [WarmClear.footprint, WarmClear.mem_writes, WarmClear.mem_bank] at hi
  rw [mem_writes, mem_scratch]
  omega

theorem both_sub : WarmClear.Caches.bothWrites (shift F m n) m n ⊆ writes true F m n := by
  intro i hi
  have le := (order F m n).2.1
  unfold stop at le
  rw [WarmClear.Caches.mem_both] at hi
  rw [mem_writes, mem_scratch]
  change _ ∨ _ ∨ (shift F m n ≤ i ∧ i < WarmClear.Caches.finish (shift F m n) m n)
  omega

theorem tape_top (F m n b : ℕ) : F+n ≤ (window F m n b).hi := by
  change F+n ≤ finish F m n
  rw [finish_eq]; omega

theorem handoff (e : Source p F B t s) (a : Armed p F B t x.mem)
    (draw : TapeRAM.TapeRun (window F m n b) P x F n) (w : Tape n) :
    Drawn p F B t w (TapeRAM.tapeOut x w).mem := by
  have fr := draw.call.frame (TapeRAM.tapeLaw_mem w)
  obtain ⟨args, src⟩ := WarmTargets.handoff (e.layout b) e.apart a.regs a.matrix a.target
    w (draw.args w) (draw.resident w) fr
  have hi := e.low
  have keep (i : ℕ) (h : 209 ≤ i ∧ i < 235) : (TapeRAM.tapeOut x w).mem i = x.mem i := by
    apply fr
    simp only [TapeRAM.tapeWrites, TapeRAM.descriptors, TapeRAM.writerRegs, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  exact ⟨a.ptr.keep fun i _ => keep i (by omega), args, src,
    (keep _ (by decide)).trans a.height, (keep _ (by decide)).trans a.free⟩

/-- The destination of the sampler is the caller's F. -/
theorem Armed.tape_prefix (a : Armed p F B t u) (high : 265 ≤ F) :
    PrefixIn TapeRAM.tapeText u (TapeRAM.tapeTicks n) (TapeRAM.tapeWrites F n) :=
  TapeRAM.tape_prefixIn (by omega) (tape_top F m n 0) a.regs.toArgs

#print axioms head_runs
#print axioms handoff
#print axioms Armed.tape_prefix
end CVPRelease.HotSetup
