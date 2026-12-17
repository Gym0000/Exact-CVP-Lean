import ExactCVP.ReleaseGridFilterLayout

/-! # Entry adapters and two paid indirect loads -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

theorem init_exact (l : Room W a C p b 0 d qs) (h : Input a C p b d qs u) :
    Exact W (block initOps) u 9 (writes b 0) (fun v =>
      Cursor p qs.length b 0 d v ∧ v 119 = (b : ℤ)) := by
  apply Exact.of_block initOps
  · have cap := l.capacity
    have high := l.top
    have grid := l.lay.gridEnd
    have depth := l.depth
    have wp := CenterRAM.addrWord (W := W) (show p ≤ W.hi by omega)
    have wj := CenterRAM.addrWord (W := W) (show qs.length ≤ W.hi by omega)
    have wb := CenterRAM.addrWord (W := W) (show b ≤ W.hi by omega)
    have wd := CenterRAM.addrWord (W := W) (show d ≤ W.hi by omega)
    have wc : bits (16 : ℤ) ≤ (W.env 0).width := address_word (i := 16) (by omega)
    have wo : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
    change 1 ≤ _ at wo
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.ports.grid, h.ports.size, h.ports.depth, h.free]
    omega
  · simp [initOps, writesIn, Named.Op.lower, writeAddress, mem_writes, mem_scratch]
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.ports.grid, h.ports.size, h.ports.depth, h.free]

theorem Room.data (l : Room W a C p b k d (q :: qs)) :
    addressBits q.1 ≤ (W.env 0).width ∧ addressBits q.2 ≤ (W.env 0).width := by
  have fit := l.fits q List.mem_cons_self
  have := fit.word
  obtain ⟨x,y,_⟩ := fit.raw
  change addressBits q.1 ≤ _ at x
  change addressBits q.2 ≤ _ at y
  omega

theorem fetch_safe (l : Room W a C p b k d (q :: qs)) (h : PairAt u p q)
    (c : Cursor p (qs.length+1) b k d u) : safeBlock W fetchOps u := by
  have high := l.lay.gridHigh
  have cap := l.capacity
  have gr := l.lay.gridEnd
  rw [List.length_cons] at cap gr
  have wp := CenterRAM.addrWord (W := W) (show p ≤ W.hi by omega)
  have wp' : bits ((p:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wl : bits ((qs.length:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wo : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have eff : ((p:ℤ)+1).toNat = p+1 := by omega
  have ne₁ : p+1 ≠ 212 := by omega
  have ne₂ : p+1 ≠ 112 := by omega
  obtain ⟨wn,wd⟩ := l.data
  change 1 ≤ _ at wo
  simp [fetchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, c.ptr, c.left, c.one, c.zero, h.1, h.2,
    eff, ne₁, ne₂]
  omega

theorem fetch_exact (l : Room W a C p b k d (q :: qs)) (src : Source a C p (q :: qs) u)
    (c : Cursor p (qs.length+1) b k d u) :
    Exact W (block fetchOps) u 7 scratch (fun v =>
      Cursor (p+2) qs.length b k d v ∧ WindowStep.Input a 0 C (fraction q) v) := by
  have h := src.split.1
  have wr : writesIn scratch fetchOps u := by
    simp [fetchOps, writesIn, Named.Op.lower, writeAddress, mem_scratch]
  have stable := src.frame l.lay ((evalBlock_frame wr).mono
    ((scratch_sub b 0).trans (Finset.subset_insert _ _)))
  have high := l.lay.gridHigh
  have eff : ((p:ℤ)+1).toNat = p+1 := by omega
  have ne₁ : p+1 ≠ 212 := by omega
  have ne₂ : p+1 ≠ 112 := by omega
  apply Exact.of_block fetchOps (fetch_safe l h c) wr
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩, stable.rank, stable.base, ?_, ?_, ?_, stable.resident⟩
  all_goals simp [fetchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    c.ptr, c.left, c.dest, c.count, c.one, c.threshold, c.zero, h.1, h.2, fraction,
    eff, ne₁, ne₂]
  omega

theorem finish_exact (top : 256 < W.hi) (cap : b ≤ W.hi)
    (c : Cursor p 0 b k d u) :
    Exact W (block finishOps) u 1 {212} (fun v => v 212 = (b : ℤ)) := by
  apply Exact.of_block finishOps
  · have wb := CenterRAM.addrWord cap
    simp [finishOps, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
      c.dest, c.zero]
    omega
  · simp [finishOps, writesIn, Named.Op.lower, writeAddress]
  · simp [finishOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, c.dest, c.zero]

#print axioms init_exact
#print axioms fetch_exact
#print axioms finish_exact

end CVPRelease.GridFilter
