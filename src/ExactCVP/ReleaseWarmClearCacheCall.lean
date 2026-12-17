import ExactCVP.ReleaseWarmClearCacheCode

/-! # Passing a physical scale, columns and target to CacheRAM -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Caches
open GramScale (columns rhs)

variable {W : Window} {s u : Memory} {p q a m n b f : ℕ} {r : Fin 256}
  {B : Basis m n} {t : Fin m → ℚ} {D : ℤ}

/-- The operand r points to a cell just beyond the packed Gram table.
Subtract its length to obtain the original base. -/
theorem select_exact (layout : CacheRAM.Layout W p q a m n)
    (endp : q+(m*n+m) < p) (slot : 235 < r.val)
    (height : s 209 = (m : ℤ)) (cols : s 201 = (n : ℤ)) (one : s 235 = 1)
    (start : s 236 = (p : ℤ)) (len : s 237 = ((m*n+m : ℕ) : ℤ))
    (ptr : s r.val = ((q+(m*n+m) : ℕ) : ℤ)) (dest : s 240 = (a : ℤ))
    (den : s (q+(m*n+m)) = D) (small : bits D ≤ (W.env 0).width)
    (data : GramRAM.Packed s q (columns B t) (rhs B t)) :
    ∃ u, ExactRun W (block (selectOps r)) s u 6 selectRegs ∧
      CacheRAM.Initial p q a D (columns B t) (rhs B t) u := by
  have old := layout.qLow
  have pe := layout.pEnd
  have top := layout.top
  have wm : addressBits m ≤ (W.env 0).width := address_word layout.dim
  have wn : addressBits n ≤ (W.env 0).width := address_word layout.count
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wl : bits (s 237) ≤ (W.env 0).width := by rw [len]; exact address_word (by omega)
  have wptr : bits (s r.val) ≤ (W.env 0).width := by rw [ptr]; exact address_word (by omega)
  have addr : (s r.val).toNat = q+(m*n+m) := by rw [ptr, Int.toNat_natCast]
  have r₁ : r.val ≠ 210 := by omega
  have r₂ : r.val ≠ 211 := by omega
  have r₃ : r.val ≠ 212 := by omega
  have r₄ : r.val ≠ 216 := by omega
  have r₅ : r.val ≠ 230 := by omega
  have d₁ : q+(m*n+m) ≠ 210 := by omega
  have d₂ : q+(m*n+m) ≠ 211 := by omega
  have d₃ : q+(m*n+m) ≠ 212 := by omega
  have d₄ : q+(m*n+m) ≠ 216 := by omega
  have d₅ : q+(m*n+m) ≠ 230 := by omega
  have safe : safeBlock W (selectOps r) s := by
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, height, cols, one, start, dest, den,
      wm, wn, wp, wa, wl, wptr, addr, small, WarmTargets.one_width,
      r₁, r₂, r₃, r₄, r₅, d₁, d₂, d₃, d₄, d₅]
    omega
  have wr : writesIn selectRegs (selectOps r) s := by
    simp [selectOps, writesIn, Named.Op.lower, writeAddress, selectRegs]
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_, path, ⟨?_, ?_, ?_, ?_, fun j hj i => ?_⟩, ?_, ?_⟩
  case refine_5 =>
    exact (path.frame _ (by simp only [selectRegs, Finset.mem_insert, Finset.mem_singleton]
                            omega)).trans (data j hj i)
  all_goals
    simp [selectOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, height,
      cols, one, start, ptr, len, dest, den, r₁, r₂, r₃, r₄, r₅, d₁, d₂, d₃, d₄, d₅,
      show ((q : ℤ) + ((m : ℤ)*n + m)).toNat = q+(m*n+m) by omega]

theorem cache_layout (low : 257 < q) (endp : q+(m*n+m) < limit f m n)
    (left : leftCache f m n ≤ a) (right : a+CacheRAM.cells n ≤ finish f m n) (b : ℕ) :
    CacheRAM.Layout (cacheWindow f m n b) (limit f m n) q a m n ∧
    Disjoint (rg q ((n+1)*m)) (rg (limit f m n) ((n+1)*m)) := by
  unfold leftCache at left
  have sep : q+(n+1)*m ≤ limit f m n := by rw [count_eq]; omega
  have top : limit f m n + (n+1)*m ≤ a := by rw [count_eq]; exact left
  have hi : a ≤ (cacheWindow f m n b).hi := (Nat.le_add_right ..).trans right
  exact ⟨⟨by omega, low, by omega, top.trans hi, by omega, right, apart_disjoint (.inl top),
    apart_disjoint (.inl (by omega))⟩, apart_disjoint (.inl sep)⟩

/-- A single matrix and scale reach their own cache in a fully charged call.
The rank hypothesis is needed only for the optional Gram computation. -/
theorem call_exact (h : Saved f m n s) (slot : 235 < r.val)
    (low : 257 < q) (endp : q+(m*n+m) < limit f m n)
    (left : leftCache f m n ≤ a) (right : a+CacheRAM.cells n ≤ finish f m n)
    (ptr : s r.val = ((q+(m*n+m) : ℕ) : ℤ)) (dest : s 240 = (a : ℤ))
    (den : s (q+(m*n+m)) = (Twice.inputDen B t : ℤ))
    (data : GramRAM.Packed s q (columns B t) (rhs B t))
    (fields : WarmTargets.Widths (WarmTargets.width n b) B t)
    (rank : LinearIndependent ℚ B.col) :
    ∃ u, ExactRun (cacheWindow f m n b) (call r) s u (callTicks m n)
        (callWrites (limit f m n) a m n) ∧
      CacheRAM.Materialized a (LevelReuse.prepare B t) u := by
  obtain ⟨layout, sep⟩ := cache_layout low endp left right b
  have wd : bits (Twice.inputDen B t : ℤ) ≤ ((cacheWindow f m n b).env 0).width := by
    rw [← DenomRAM.public_inputDen]
    exact (DenomRAM.product_bits _).trans ((DenomRAM.payload_le (pair_fits fields)).trans
      (mag_fits f m n b))
  obtain ⟨v, select, ready⟩ := select_exact layout endp slot h.height h.cols h.one h.start
    h.length ptr dest den wd data
  obtain ⟨u, path, out⟩ := CacheRAM.full_exact layout sep ready (GramScale.independent B t rank)
    (gram_small fields) (CacheRAM.wire_den B t).1 wd le_rfl
  exact ⟨u, (select.enlarge Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right), out.cache⟩

theorem next_exact (lo : 257 < a) (hi : a+CacheRAM.cells n ≤ W.hi)
    (cur : s 240 = (a : ℤ)) (cols : s 201 = (n : ℤ)) (one : s 235 = 1) :
    ∃ u, ExactRun W (block nextOps) s u 6 {240,241} ∧
      u 240 = ((a+CacheRAM.cells n : ℕ) : ℤ) ∧ u 241 = (CacheRAM.cells n : ℤ) := by
  unfold CacheRAM.cells at hi
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wn : bits (s 201) ≤ (W.env 0).width := by rw [cols]; exact address_word (by omega)
  have w₁ : bits (s 201 * s 201) ≤ (W.env 0).width := by
    rw [cols, ← Nat.cast_mul]; exact address_word (by omega)
  have w₂ : bits (s 201 * s 201 + s 201) ≤ (W.env 0).width := by
    rw [cols, ← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have w₃ : bits (s 201 * s 201 + s 201 + s 201) ≤ (W.env 0).width := by
    rw [cols, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]; exact address_word (by omega)
  have w₄ : bits (s 201 * s 201 + s 201 + s 201 + s 201) ≤ (W.env 0).width := by
    rw [cols, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have w₅ : bits (s 201 * s 201 + s 201 + s 201 + s 201 + 1) ≤ (W.env 0).width := by
    rw [cols, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Int.natCast_succ]
    exact address_word (by omega)
  have safe : safeBlock W nextOps s := by
    simp [nextOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, cur, one, wa, wn, w₁, w₂, w₃, w₄, w₅,
      WarmTargets.one_width]
    omega
  have wr : writesIn {240,241} nextOps s := by
    simp [nextOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [nextOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      cols, cur, one, CacheRAM.cells] <;> ring

theorem exit_exact (lo : 257 < a) (hi : a+CacheRAM.cells n ≤ W.hi)
    (cur : s 240 = (a : ℤ)) (len : s 241 = (CacheRAM.cells n : ℤ)) :
    ∃ u, ExactRun W (block exitOps) s u 1 {213} ∧ u 213 = ((a+CacheRAM.cells n : ℕ) : ℤ) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wn : bits (s 241) ≤ (W.env 0).width := by rw [len]; exact address_word (by omega)
  have safe : safeBlock W exitOps s := by
    simp [exitOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, cur, wa, wn]
    omega
  have wr : writesIn {213} exitOps s := by
    simp [exitOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [exitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, cur, len]

#print axioms select_exact
#print axioms call_exact
#print axioms next_exact

end Caches
end CVPRelease.WarmClear
