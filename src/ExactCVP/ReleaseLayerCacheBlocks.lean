import ExactCVP.ReleaseLayerCacheProject

/-! # Physical exports, allocation arithmetic and cache descriptors -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open ColumnRAM (env_width)

variable {q a h b p : ℕ} {d : ℤ}

def exports : Finset ℕ := {180,181,182,183,186}
def reserved : Finset ℕ := {211,213,184}
def advanced : Finset ℕ := {185,20}
def installed : Finset ℕ := {210,212,216,230,231}

theorem export_exact (r : Room W F m n k) (hk : k ≤ n)
    (x : Projected F X y D k v) (hd : bits (scale X y D k) ≤ W.width) :
    ∃ u, ExactRun W (block exportOps) v u 5 exports ∧
      u 180 = ↑(source F m k) ∧ u 181 = scale X y D k ∧
      u 182 = ↑(matrix F m n) ∧ u 183 = ↑(target F m n k) ∧ u 186 = ↑(n-k) := by
  obtain ⟨a,b,c,d,f⟩ := order F m n k
  have t := r.top
  have e := suffix_end F m hk
  have l := r.high
  have wq : addressBits (source F m k) ≤ (W.env 0).width := address_word (i := source F m k) (by omega)
  have wp : addressBits (matrix F m n) ≤ (W.env 0).width := address_word (i := matrix F m n) (by omega)
  have wt : addressBits (target F m n k) ≤ (W.env 0).width := address_word (i := target F m n k) (by omega)
  have wh : addressBits (n-k) ≤ (W.env 0).width := address_word ((Nat.sub_le ..).trans r.count)
  have wd := hd.trans (env_width _)
  have safe : safeBlock W exportOps v := by
    simp [exportOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, x.zero, x.cols, x.den, x.mat, x.vec, x.rank,
      wq, wp, wt, wh, wd]
    omega
  have wr : writesIn exports exportOps v := by
    simp [exportOps, writesIn, Named.Op.lower, writeAddress, exports]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [exportOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, x.zero,
      x.cols, x.den, x.mat, x.vec, x.rank]

theorem reserve_exact (room : 256 < W.hi) (hh : h ≤ W.hi) (top : b+m+m*h+m ≤ W.hi)
    (vec : v 183 = ↑b) (dim : v 230 = ↑m) (rank : v 186 = ↑h) :
    ∃ u, ExactRun W (block reserveOps) v u 4 reserved ∧
      u 211 = ↑(b+m) ∧ u 184 = ↑(b+m+m*h+m) := by
  have wb : addressBits b ≤ (W.env 0).width := address_word (i := b) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wh : addressBits h ≤ (W.env 0).width := address_word hh
  have wp : bits ((b : ℤ)+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact address_word (by omega)
  have wl : bits ((m : ℤ)*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]; exact address_word (by omega)
  have wa : bits ((b : ℤ)+m+m*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]; exact address_word (by omega)
  have safe : safeBlock W reserveOps v := by
    simp [reserveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, vec, dim, rank, wb, wm, wh, wp, wl, wa]
    omega
  have wr : writesIn reserved reserveOps v := by
    simp [reserveOps, writesIn, Named.Op.lower, writeAddress, reserved]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [reserveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, vec, dim, rank]

theorem advance_exact (room : 256 < W.hi) (top : a+CacheRAM.cells h ≤ W.hi)
    (base : v 184 = ↑a) (rank : v 186 = ↑h) :
    ∃ u, ExactRun W (block advanceOps) v u 7 advanced ∧ u 185 = ↑(a+CacheRAM.cells h) := by
  unfold CacheRAM.cells at top
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wh : addressBits h ≤ (W.env 0).width := address_word (i := h) (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have sq : bits ((h : ℤ)*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]; exact address_word (by omega)
  have b₀ : bits ((a : ℤ)+h*h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have b₁ : bits ((a : ℤ)+h*h+h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]; exact address_word (by omega)
  have b₂ : bits ((a : ℤ)+h*h+h+h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have b₃ : bits ((a : ℤ)+h*h+h+h+h) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W advanceOps v := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, base, rank, wa, wh, one, sq, b₀, b₁, b₂, b₃]
    omega
  have wr : writesIn advanced advanceOps v := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress, advanced]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, base, rank,
    CacheRAM.cells]
  ring

theorem install_exact (lay : CacheRAM.Layout W p q a m h) (hd : bits d ≤ W.width)
    (zero : v 217 = 0) (dim : v 230 = ↑m) (cols : v 180 = ↑q)
    (rank : v 186 = ↑h) (base : v 184 = ↑a) (den : v 181 = d) :
    ∃ u, ExactRun W (block installOps) v u 5 installed ∧
      u 210 = ↑m ∧ u 212 = ↑q ∧ u 216 = ↑h ∧ u 230 = ↑a ∧ u 231 = d := by
  have room := lay.room
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have wh : addressBits h ≤ (W.env 0).width := address_word lay.count
  have wq : addressBits q ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans lay.qEnd)
  have wa : addressBits a ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans lay.top)
  have wd := hd.trans (env_width _)
  have safe : safeBlock W installOps v := by
    simp [installOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, dim, cols, rank, base, den, wm, wh, wq, wa, wd]
    omega
  have wr : writesIn installed installOps v := by
    simp [installOps, writesIn, Named.Op.lower, writeAddress, installed]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [installOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero, dim,
      cols, rank, base, den]

#print axioms export_exact
#print axioms reserve_exact
#print axioms advance_exact
#print axioms install_exact

end CVPRelease.LayerCache
