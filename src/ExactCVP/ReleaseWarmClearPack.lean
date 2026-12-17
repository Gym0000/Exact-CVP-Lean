import ExactCVP.ReleaseWarmClearStage

/-!
# Physical conversion to the Gram library layout

The scoring matrix stays at its original address. Its target slice is
copied intact after the transposed rectangle. A final indirect store
archives the product, even if both arrays were empty.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

variable {W : Window} {s : Memory} {q m n l p : ℕ} {D : ℤ}
  {X : GramCore.Data m n} {y : GramCore.Column m}

theorem reserve_exact (low : 257 < q) (top : q+l ≤ W.hi)
    (src : s 212 = (q : ℤ)) (len : s 210 = (l : ℤ)) :
    ∃ u, ExactRun W (block reserveOps) s u 2 {43,213} ∧
      u 43 = ((q+l : ℕ) : ℤ) ∧ u 213 = ((q+l : ℕ) : ℤ) := by
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wl : addressBits l ≤ (W.env 0).width := address_word (i := l) (by omega)
  have safe : safeBlock W reserveOps s := by
    simp [reserveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, Finsupp.update_apply, operands,
      memoryAddresses, src, len, wq, wl]
    omega
  have writes : writesIn {43,213} reserveOps s := by
    simp [reserveOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_, ?_⟩ <;>
    simp [reserveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, src, len]

theorem close_exact (low : 257 < p) (top : p+1 ≤ W.hi)
    (ptr : s 213 = (p : ℤ)) (den : s 220 = D) (wd : bits D ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block closeOps) s u 3 (writes p (p+1)) ∧
      u p = D ∧ u 213 = ((p+1 : ℕ) : ℤ) := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have diff : 213 ≠ p := by omega
  have safe : safeBlock W closeOps s := by
    simp [closeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, den, wp, diff, wd, WarmTargets.one_width]
    omega
  have wr : writesIn (writes p (p+1)) closeOps s := by
    simp [closeOps, writesIn, Named.Op.lower, writeAddress, ptr, mem_writes, mem_bank]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [closeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      ptr, den, diff, Ne.symm diff, show p ≠ 43 by omega]

structure PackInput (q : ℕ) (X : GramCore.Data m n) (y : GramCore.Column m)
    (s : Memory) : Prop where
  height : s 209 = (m : ℤ)
  cols : s 201 = (n : ℤ)
  src : s 212 = (q : ℤ)
  len : s 210 = ((m*n+m : ℕ) : ℤ)
  rect : s 40 = ((m*n : ℕ) : ℤ)
  matrix : TableAt s q (GramRebase.matrix X)
  target : RowAt s (q+m*n) y

theorem pack_exact (low : 257 < q) (hn : n ≤ W.hi) (base : p = q+(m*n+m))
    (top : p+(m*n+m) ≤ W.hi) (input : PackInput q X y s)
    (small : GramRAM.Small (W.env 0).width X y) :
    ∃ u, ExactRun W packGram s u (packTicks m n) (writes p (p+(m*n+m))) ∧
      u 213 = ((p+(m*n+m) : ℕ) : ℤ) ∧ GramRAM.Packed u p X y ∧ u 220 = s 220 := by
  have hp : 257 < p := by omega
  have stop : p+n*m+m = p+(m*n+m) := by rw [Nat.mul_comm n m]; omega
  obtain ⟨v, reserve, endPtr, next⟩ := reserve_exact (W := W) low (by omega) input.src input.len
  have sub : ({43,213} : Finset ℕ) ⊆ writes p (p+(m*n+m)) :=
    Finset.Subset.trans (show ({43,213} : Finset ℕ) ⊆ bank by decide) Finset.subset_union_left
  have head := reserve.enlarge sub
  have mat := keep_table head.frame low (by omega) input.matrix
  rw [← base] at next
  obtain ⟨a, trans, free, cols⟩ := transpose_exact low (by omega) (by omega) (by omega) hn
    ((reserve.frame 212 (by decide)).trans input.src) ((reserve.frame 40 (by decide)).trans input.rect)
    ((reserve.frame 209 (by decide)).trans input.height) ((reserve.frame 201 (by decide)).trans input.cols)
    next mat (fun i j => small.1 j i)
  have sub₁ : scanWrites p (p+n*m) ⊆ writes p (p+(m*n+m)) := scan_sub le_rfl (by omega)
  have keep := scan_keep trans.frame hp
  have fr := head.frame.trans (trans.frame.mono sub₁)
  have last := keep_row fr (by omega) (by omega) input.target
  have ptr := (keep 43 (by decide) (by decide) (by decide)).trans endPtr
  rw [← Nat.add_assoc] at ptr
  have length := (fr 209 (by rw [mem_writes, mem_bank]; omega)).trans input.height
  obtain ⟨u, vec, finish, target⟩ := copy_exact (e := r[43]) (r := r[209])
    (by omega) (by omega) (by omega) ptr length (by decide) free last small.2
  have sub₂ : scanWrites (p+n*m) (p+n*m+m) ⊆ writes p (p+(m*n+m)) :=
    scan_sub (by omega) stop.le
  have table := keep_table (vec.frame.mono (scan_sub le_rfl le_rfl)) hp le_rfl cols
  rw [stop] at finish
  refine ⟨u, head.seq ((trans.enlarge sub₁).seq (vec.enlarge sub₂)), finish,
    GramRAM.packed_iff.mpr ⟨table, target⟩, ?_⟩
  rw [scan_keep vec.frame (by omega) 220 (by decide) (by decide) (by decide),
    keep 220 (by decide) (by decide) (by decide), reserve.frame 220 (by decide)]

theorem keep_packed {u : Memory} {z : ℕ} (fr : SameOutside (writes p z) s u)
    (low : 257 < q) (sep : q+(m*n+m) ≤ p) (data : GramRAM.Packed s q X y) :
    GramRAM.Packed u q X y := by
  rw [Nat.mul_comm m n] at sep
  exact GramRAM.packed_iff.mpr ⟨keep_table fr low (by omega) data.col,
    keep_row fr (by omega) (by omega) data.target⟩

#print axioms packGram
#print axioms close_exact
#print axioms pack_exact

end CVPRelease.WarmClear
