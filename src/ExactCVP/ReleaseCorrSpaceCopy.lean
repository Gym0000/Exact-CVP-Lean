import ExactCVP.ReleaseCorrSpaceSetup

/-! # A four-instruction prologue and the physical countdown copy -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed)
open CorrInit (Region rowWrites mem_rowWrites transferLog replaceTicks)

variable {m n K R w src dst len : ℕ} {p : Plan} {u v : Memory} {W : Window}

/-- The length may be zero with either factor arbitrarily large, so
the bounds on the factors are separate. -/
theorem copy_exact (a b d s : Fin 256) {i j : ℕ} {x : Fin len → ℤ}
    (la : 100 ≤ a.val) (ld : 100 ≤ d.val) (ls : 100 ≤ s.val)
    (r : Region W true src dst len) (hi : i ≤ W.hi) (hj : j ≤ W.hi)
    (prod : i*j = len) (ha : u a.val = ↑i)
    (hb : (if b.val = 8 then (1 : ℤ) else u b.val) = ↑j)
    (hd : u d.val = ↑dst) (hs : u s.val = ↑src)
    (data : RowAt u src x) (fit : ∀ l, bits (x l) ≤ (W.env 0).width) :
    (∃ v, ExactRun W (copyText a b d s) u v (replaceTicks len) (rowWrites dst len) ∧
      RowAt v dst x) ∧ Observed (copyText a b d s) u (transferLog true src dst x) := by
  have lo := r.high
  have sd := r.endDst
  have ss := r.endSrc
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word hi
  have wj : addressBits j ≤ (W.env 0).width := address_word hj
  have wd : addressBits dst ≤ (W.env 0).width := address_word (i := dst) (by omega)
  have ws : addressBits src ≤ (W.env 0).width := address_word (i := src) (by omega)
  have a8 : a.val ≠ 8 := by omega
  have d8 : d.val ≠ 8 := by omega
  have d9 : d.val ≠ 9 := by omega
  have s8 : s.val ≠ 8 := by omega
  have s9 : s.val ≠ 9 := by omega
  have s10 : s.val ≠ 10 := by omega
  have safe : safeBlock W (cursors a b d s) u := by
    simp [a8, d8, d9, s8, s9, s10, cursors, safeBlock, safeOp, lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ha, hb, hd, hs]
    omega
  have wr : writesIn CorrInit.scratch (cursors a b d s) u := by
    simp [cursors, writesIn, lower, Op.writeAddress, CorrInit.mem_scratch]
  refine CorrInit.transfer_exact r (ExactRun.ofBlock _ safe wr) ?_
    (Observed.ops _ (by simp [cursors, lower]) rfl) data fit
  constructor <;> simp [a8, d8, d9, s8, s9, s10, cursors, evalBlock, lower, Op.eval,
    Finsupp.update_apply, ha, hb, hd, hs, ← prod]

theorem region (lo : 257 ≤ src) (before : src + len ≤ dst) (hi : dst + len ≤ W.hi) :
    Region W true src dst len :=
  ⟨by omega, hi, by omega, fun _ l => by rw [mem_rowWrites]; omega⟩

namespace Bounds

variable (h : Bounds p m n K R)
include h

theorem matrixRegion (w : ℕ) :
    Region (p.window m n K R w) true p.matrix (p.x n K R) (m*n) := by
  have := p.order m n K R
  have := h.matrixEnd
  exact region h.matrix (by omega) (by change _ ≤ p.stop m n K R; omega)

theorem targetRegion (w : ℕ) :
    Region (p.window m n K R w) true p.target (p.y m n K R) m := by
  have := p.order m n K R
  have := h.targetEnd
  exact region h.target (by omega) (by change _ ≤ p.stop m n K R; omega)

theorem movesRegion (w : ℕ) :
    Region (p.window m n K R w) true p.moves (p.table m n K R) (K*n) := by
  have := p.order m n K R
  have := h.movesEnd
  exact region h.moves (by omega) le_rfl

end Bounds

theorem Prepared.afterCopy (a : Prepared p m n K R u) (lo : 256 < dst)
    (fr : SameOutside (rowWrites dst len) u v) : Prepared p m n K R v :=
  a.keep fun i _ _ => fr _ (by rw [mem_rowWrites]; omega)

theorem row_before {l start : ℕ} {x : Fin l → ℤ} (h : RowAt u start x)
    (high : 256 < start) (before : start + l ≤ dst)
    (fr : SameOutside (rowWrites dst len) u v) : RowAt v start x :=
  fun i => (fr _ (by rw [mem_rowWrites]; omega)).trans (h i)

#print axioms copy_exact
#print axioms Bounds.movesRegion

end CVPRelease.CorrSpace
