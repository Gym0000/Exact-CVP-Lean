import ExactCVP.ReleaseDualDedupCode

/-! # Paid register transfers and the common bump allocator -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

/-- The initial state of either allocation, already using the original r, m and p. -/
structure PassArgs (x p F r m : ℕ) (s : Memory) : Prop where
  source : s 210 = (x : ℤ)
  count : s 211 = (r : ℤ)
  dim : s 212 = (m : ℤ)
  pairs : s 220 = (p : ℤ)
  start : s 214 = (F : ℤ)

/-- Count, dense row base, dense pair base, and source-position base, respectively. -/
structure Pointers (c d i j F r m k : ℕ) (s : Memory) : Prop where
  count : s c = (k : ℤ)
  dest : s d = (rows F r : ℤ)
  ids : s i = (payload F r m : ℤ)
  pos : s j = (positions F r : ℤ)

theorem dim_word {w : ℕ} (hw : DistinctRows.width r m w ≤ W.width) :
    addressBits m ≤ (W.env 0).width := by
  have dim := PackRows.dim_le w m
  rw [DistinctRows.width_eq] at hw
  apply (Setup.size_self m).trans
  simp only [Window.env]
  omega

theorem enter_exact (l : Layout x y p F r m) (endpt : F ≤ W.hi)
    (wm : addressBits m ≤ (W.env 0).width) (h : Args x y p F r m s) :
    ∃ v, ExactRun W (block enterOps) s v 6 enterRegs ∧ PassArgs x p F r m v := by
  have room := l.high
  have := l.mid.bound
  have := l.pairs.bound
  have wx : addressBits x ≤ (W.env 0).width := address_word (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wr : addressBits r ≤ (W.env 0).width := address_word (by omega)
  have wf : addressBits F ≤ (W.env 0).width := address_word endpt
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W enterOps s := by
    simp [enterOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.mid, h.count, h.dim, h.pairs, h.free,
      wx, wr, wm, wp, wf, one]
    omega
  have wrs : writesIn enterRegs enterOps s := by
    simp [enterOps, enterRegs, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wrs, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [enterOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.mid, h.count, h.dim, h.pairs, h.free]

theorem alloc_exact (high : 256 < F) (endpt : advance F r m ≤ W.hi)
    (wm : addressBits m ≤ (W.env 0).width) (h : PassArgs x p F r m s) :
    ∃ v, ExactRun W (block allocOps) s v 7 allocRegs ∧
      DedupPayload.AutoArgs v (bases x F r) p (payload F r m) r m ∧
      v 234 = (advance F r m : ℤ) := by
  unfold advance payload rows positions at endpt
  have wr : addressBits r ≤ (W.env 0).width := address_word (by omega)
  have wf : addressBits F ≤ (W.env 0).width := address_word (by omega)
  have wa := address_word (w := W) (i := F+r) (by omega)
  have wb := address_word (w := W) (i := F+r+r) (by omega)
  have wc := address_word (w := W) (i := F+r+r+r) (by omega)
  have wd := address_word (w := W) (i := r*m) (by omega)
  have we := address_word (w := W) (i := F+r+r+r+r*m) (by omega)
  have wg := address_word (w := W) (i := r+r) (by omega)
  push_cast at wa wb wc wd we wg
  have safe : safeBlock W allocOps s := by
    simp [allocOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.start, h.count, h.dim, wr, wf, wm,
      wa, wb, wc, wd, we, wg]
    omega
  have wrs : writesIn allocRegs allocOps s := by
    simp [allocOps, allocRegs, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wrs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [allocOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.start, h.count, h.dim, h.source, h.pairs, bases, advance, payload, rows, positions,
      mul_two]

/-- No count is reloaded from the input. In particular 211 is still r when 22 is k. -/
theorem switch_exact (l : Layout x y p F r m) (endpt : advance F r m ≤ W.hi)
    (len : k ≤ r) (ptr : Pointers 22 217 221 216 F r m k s)
    (count : s 211 = (r : ℤ)) (dim : s 212 = (m : ℤ)) (pairs : s 220 = (p : ℤ))
    (delta : s 232 = (y : ℤ)) (next : s 234 = (advance F r m : ℤ)) :
    ∃ v, ExactRun W (block switchOps) s v 7 switchRegs ∧
      PassArgs y p (advance F r m) r m v ∧ Pointers 235 236 237 238 F r m k v := by
  have room := l.high
  have := l.delta.bound
  have wf : addressBits (advance F r m) ≤ (W.env 0).width := address_word endpt
  unfold advance payload rows positions at endpt
  have wy : addressBits y ≤ (W.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (by omega)
  have wr : addressBits (rows F r) ≤ (W.env 0).width :=
    address_word (i := rows F r) (by unfold rows positions; omega)
  have wi : addressBits (payload F r m) ≤ (W.env 0).width :=
    address_word (i := payload F r m) (by unfold payload rows positions; omega)
  have wj : addressBits (positions F r) ≤ (W.env 0).width :=
    address_word (i := positions F r) (by unfold positions; omega)
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W switchOps s := by
    simp [switchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr.count, ptr.dest, ptr.ids, ptr.pos, delta, next,
      wk, wr, wi, wj, wy, wf, one]
    omega
  have wrs : writesIn switchRegs switchOps s := by
    simp [switchOps, switchRegs, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wrs, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [switchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      ptr.count, ptr.dest, ptr.ids, ptr.pos, count, dim, pairs, delta, next]

#print axioms dim_word
#print axioms enter_exact
#print axioms alloc_exact
#print axioms switch_exact

end CVPRelease.DualDedup
